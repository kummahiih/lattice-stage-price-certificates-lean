module

public import LatticeStagePrices.Piercing
public import LatticeStagePrices.Reduction

/-!
# Minimum number of prices at optimal signed clearance

At half the joint gap some trimmed intervals are singletons. A weak margin
constraint includes their endpoints, so the greedy choice is the least
remaining right endpoint itself. Touching closed intervals share that price.
-/

@[expose] public section

namespace LatticeStagePrices

namespace Closed

variable {ι : Type*}

/-- Every closed interval contains a listed price. -/
def Hits (l u : ι → ℝ) (s : Finset ι) (S : Finset ℝ) : Prop :=
  ∀ i ∈ s, ∃ t ∈ S, l i ≤ t ∧ t ≤ u i

/-- Pairwise disjoint closed intervals drawn from the given family. -/
def Packing (l u : ι → ℝ) (s D : Finset ι) : Prop :=
  D ⊆ s ∧ (D : Set ι).PairwiseDisjoint (fun i => Set.Icc (l i) (u i))

variable {l u : ι → ℝ} {s D : Finset ι} {S : Finset ℝ}

/-- Select a distinct price for each member of the packing. -/
theorem packing_le_hits (hD : Packing l u s D) (hS : Hits l u s S) :
    D.card ≤ S.card := by
  have pick : ∀ i : D, ∃ t : S, t.val ∈ Set.Icc (l i.val) (u i.val) := by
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

/-- Greedy optimality for finite families of nonempty closed intervals. -/
theorem exists_equal (h : ∀ i ∈ s, l i ≤ u i) :
    ∃ (S : Finset ℝ) (D : Finset ι), Hits l u s S ∧ Packing l u s D ∧ S.card = D.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨∅, ∅, by simp [Hits], by simp [Packing], rfl⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s u hs
    let rest := s.filter (fun j => u i < l j)
    have hsub : rest ⊆ s := Finset.filter_subset _ _
    have hi' : i ∉ rest := fun hmem => (h i hi).not_gt (Finset.mem_filter.mp hmem).2
    have hss : rest ⊂ s := ⟨hsub, fun hrev => hi' (hrev hi)⟩
    obtain ⟨P, R, hP, hR, hcard⟩ := ih rest hss (fun j hj => h j (hsub hj))
    have cover : Hits l u s (insert (u i) P) := by
      intro j hj
      rcases le_or_gt (l j) (u i) with hleft | hright
      · exact ⟨u i, Finset.mem_insert_self _ _, hleft, hmin j hj⟩
      · obtain ⟨v, hv, hv'⟩ := hP j (Finset.mem_filter.mpr ⟨hj, hright⟩)
        exact ⟨v, Finset.mem_insert_of_mem hv, hv'⟩
    have pack : Packing l u s (insert i R) := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hi, fun j hj => hsub (hR.1 hj)⟩, ?_⟩
      rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
      refine ⟨hR.2, ?_⟩
      intro j hj _
      have hsep : u i < l j := (Finset.mem_filter.mp (hR.1 hj)).2
      exact Set.disjoint_left.mpr fun _ h₁ h₂ => hsep.not_ge (h₂.1.trans h₁.2)
    refine ⟨_, _, cover, pack, Nat.le_antisymm ?_ (packing_le_hits pack cover)⟩
    have hiR : i ∉ R := fun hiR => hi' (hR.1 hiR)
    rw [Finset.card_insert_of_notMem hiR, ← hcard]
    exact Finset.card_insert_le _ _

end Closed

namespace Model

variable {X Y R W : Type*} (M : Model X Y R W)

/-- Weak clearance tests precisely the closed, trimmed rectangle intervals. -/
theorem clearance_ge_iff (S : Finset ℝ) (hS : S.Nonempty) (δ : ℝ) :
    δ ≤ M.clearance S hS ↔
      Closed.Hits (fun w => M.lo w + δ) (fun w => M.hi w - δ) M.domains S := by
  unfold clearance Closed.Hits
  rw [Finset.le_inf'_iff]
  apply forall_congr'
  intro w
  apply forall_congr'
  intro _
  unfold bestMargin
  rw [Finset.le_sup'_iff]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  unfold signedMargin
  rw [le_min_iff]
  constructor <;> intro h <;> constructor <;> linarith

/-- At the best signed clearance, a shortest list and a largest packing of
closed trimmed intervals certify one another. This also covers zero or
negative gaps, when this is an optimization of signed margins only. -/
theorem shortest_optimal_list :
    ∃ (S : Finset ℝ) (hS : S.Nonempty) (D : Finset W),
      M.clearance S hS = M.gap / 2 ∧
      Closed.Packing (fun w => M.lo w + M.gap / 2)
        (fun w => M.hi w - M.gap / 2) M.domains D ∧
      S.card = D.card ∧ S.card ≤ M.domains.card ∧
      (∀ (T : Finset ℝ) (hT : T.Nonempty), M.clearance T hT = M.gap / 2 → S.card ≤ T.card) ∧
      (∀ E, Closed.Packing (fun w => M.lo w + M.gap / 2)
        (fun w => M.hi w - M.gap / 2) M.domains E → E.card ≤ D.card) := by
  have pos : ∀ w ∈ M.domains, M.lo w + M.gap / 2 ≤ M.hi w - M.gap / 2 := by
    intro w hw
    have hw' : M.gap ≤ M.hi w - M.lo w := Finset.inf'_le _ hw
    linarith
  obtain ⟨S, D, hs, hd, he⟩ := Closed.exists_equal
    (l := fun w => M.lo w + M.gap / 2) (u := fun w => M.hi w - M.gap / 2) pos
  obtain ⟨w, hw⟩ := M.active
  obtain ⟨t, ht, _⟩ := hs w hw
  have hS : S.Nonempty := ⟨t, ht⟩
  have eq := le_antisymm (M.clearance_le_half S hS) ((M.clearance_ge_iff S hS _).mpr hs)
  refine ⟨S, hS, D, eq, hd, he, he.le.trans (Finset.card_le_card hd.1), ?_, ?_⟩
  · intro T hT ht
    exact he.le.trans (Closed.packing_le_hits hd ((M.clearance_ge_iff T hT _).mp ht.ge))
  · intro E hE
    exact (Closed.packing_le_hits hE hs).trans_eq he

/-- Exact budget test for attaining half the least width. -/
theorem optimal_budget (n : ℕ) :
    (∃ (S : Finset ℝ) (hS : S.Nonempty), M.clearance S hS = M.gap / 2 ∧ S.card ≤ n) ↔
      ∀ D, Closed.Packing (fun w => M.lo w + M.gap / 2)
         (fun w => M.hi w - M.gap / 2) M.domains D → D.card ≤ n := by
  obtain ⟨S, hS, D, eq, hd, he, _, small, large⟩ := M.shortest_optimal_list
  constructor
  · rintro ⟨T, hT, ht, hn⟩ E hE
    exact (large E hE).trans (he.ge.trans ((small T hT ht).trans hn))
  · intro h
    exact ⟨S, hS, eq, he.le.trans (h D hd)⟩

end Model

end LatticeStagePrices
