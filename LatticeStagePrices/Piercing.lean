module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Order.Interval.Set.Basic

/-!
# Piercing a finite family of open intervals

A price list hits every interval if each contains at least one of its prices.
A disjoint subfamily gives a lower bound on the list size. The greedy proof
chooses a price strictly below the least upper endpoint. Intervals beginning
exactly at that endpoint are left for the next step.
-/

@[expose] public section

namespace LatticeStagePrices.Piercing

variable {ι : Type*}

/-- Every indexed interval contains a listed price. -/
def Hits (l u : ι → ℝ) (s : Finset ι) (S : Finset ℝ) : Prop :=
  ∀ i ∈ s, ∃ t ∈ S, l i < t ∧ t < u i

/-- The selected indices belong to the family and their open intervals are pairwise disjoint. -/
def Packing (l u : ι → ℝ) (s D : Finset ι) : Prop :=
  D ⊆ s ∧ (D : Set ι).PairwiseDisjoint (fun i => Set.Ioo (l i) (u i))

variable {l u : ι → ℝ} {s D : Finset ι} {S : Finset ℝ}

/-- A list remains valid for any family whose members each contain an old interval.
This allows repeated intervals, passage to a subfamily and widening of endpoints. -/
theorem Hits.of_containment {κ : Type*} {l' u' : κ → ℝ} {s' : Finset κ}
    (hS : Hits l u s S)
    (h : ∀ i ∈ s', ∃ j ∈ s, l' i ≤ l j ∧ u j ≤ u' i) : Hits l' u' s' S := by
  intro i hi
  obtain ⟨j, hj, hl, hu⟩ := h i hi
  obtain ⟨t, ht, h₁, h₂⟩ := hS j hj
  exact ⟨t, ht, hl.trans_lt h₁, h₂.trans_le hu⟩

/-- Distinct intervals of a packing must be hit by different prices. -/
theorem packing_le_hits (hD : Packing l u s D) (hS : Hits l u s S) :
    D.card ≤ S.card := by
  have pick : ∀ i : D, ∃ t : S, t.val ∈ Set.Ioo (l i.val) (u i.val) := by
    intro i
    obtain ⟨t, ht, h⟩ := hS i.val (hD.1 i.property)
    exact ⟨⟨t, ht⟩, h⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp pick
  apply Finset.card_le_card_of_injective (f := f)
  intro i j heq
  apply Subtype.ext
  by_contra hne
  have hi := hf i
  rw [heq] at hi
  exact Set.disjoint_left.mp (hD.2 i.property j.property hne) hi (hf j)

/-- Gallai's theorem for finite families of nonempty open real intervals.
The two witnesses certify optimality of one another by `packing_le_hits`. -/
theorem exists_equal (h : ∀ i ∈ s, l i < u i) :
    ∃ (S : Finset ℝ) (D : Finset ι), Hits l u s S ∧ Packing l u s D ∧ S.card = D.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, ∅, by simp [Hits], by simp [Packing], rfl⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s u hs
    -- Choose one price for all intervals beginning before the first right endpoint.
    let first := s.filter (fun j => l j < u i)
    have hfirst : i ∈ first := Finset.mem_filter.mpr ⟨hi, h i hi⟩
    obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image first l ⟨i, hfirst⟩
    obtain ⟨t, hlt, htu⟩ := exists_between (Finset.mem_filter.mp hb).2
    -- The unhit intervals are disjoint from the marked interval i.
    let rest := s.filter (fun j => u i ≤ l j)
    have hsub : rest ⊆ s := Finset.filter_subset _ _
    have hi' : i ∉ rest := fun hmem => (h i hi).not_ge (Finset.mem_filter.mp hmem).2
    have hss : rest ⊂ s := ⟨hsub, fun hrev => hi' (hrev hi)⟩
    obtain ⟨P, R, hP, hR, hcard⟩ := ih rest hss (fun j hj => h j (hsub hj))
    have cover : Hits l u s (insert t P) := by
      intro j hj
      rcases lt_or_ge (l j) (u i) with hleft | hright
      · have hj' : j ∈ first := Finset.mem_filter.mpr ⟨hj, hleft⟩
        exact ⟨t, Finset.mem_insert_self _ _, (hmax j hj').trans_lt hlt, htu.trans_le (hmin j hj)⟩
      · obtain ⟨v, hv, hv'⟩ := hP j (Finset.mem_filter.mpr ⟨hj, hright⟩)
        exact ⟨v, Finset.mem_insert_of_mem hv, hv'⟩
    have pack : Packing l u s (insert i R) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hi, fun j hj => hsub (hR.1 hj)⟩, ?_⟩
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hR.2, ?_⟩
      intro j hj _
      have hsep : u i ≤ l j := (Finset.mem_filter.mp (hR.1 hj)).2
      exact Set.disjoint_left.mpr fun _ h₁ h₂ => (h₁.2.trans_le hsep).not_ge h₂.1.le
    refine ⟨_, _, cover, pack, Nat.le_antisymm ?_ (packing_le_hits pack cover)⟩
    have hiR : i ∉ R := fun hiR => hi' (hR.1 hiR)
    rw [Finset.card_insert_of_notMem hiR, ← hcard]
    exact Finset.card_insert_le _ _

/-- A price budget suffices exactly when it bounds every disjoint subfamily. -/
theorem budget_iff (h : ∀ i ∈ s, l i < u i) (n : ℕ) :
    (∃ S : Finset ℝ, Hits l u s S ∧ S.card ≤ n) ↔
      ∀ D : Finset ι, Packing l u s D → D.card ≤ n := by
  constructor
  · rintro ⟨S, hS, hcard⟩ D hD
    exact (packing_le_hits hD hS).trans hcard
  · intro bound
    obtain ⟨S, D, hS, hD, hcard⟩ := exists_equal h
    exact ⟨S, hS, hcard.le.trans (bound D hD)⟩

end LatticeStagePrices.Piercing
