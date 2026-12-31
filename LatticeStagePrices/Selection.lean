module

public import LatticeStagePrices.Piercing
public import LatticeStagePrices.Reduction

/-!
# Price selection for the entire realization family

The reduction gives a cofinal set of endpoint pairs ordered by interval inclusion.
Here we compare its minimal pairs with those of the original family, and pass
the interval minimax theorem through the two implications of the reduction.
-/

@[expose] public section

namespace LatticeStagePrices.Model

variable {X Y R W : Type*} (M : Model X Y R W)

/-- A pair of realized endpoints with no strictly tighter realized pair. -/
def MinimalReal (l u : ℝ) : Prop :=
  (∃ r, M.left r = l ∧ M.right r = u) ∧
  ∀ r, l ≤ M.left r → M.right r ≤ u → M.left r = l ∧ M.right r = u

/-- An analogous predicate for the retained rectangle endpoints. -/
def MinimalRect (l u : ℝ) : Prop :=
  (∃ w ∈ M.domains, M.lo w = l ∧ M.hi w = u) ∧
  ∀ w ∈ M.domains, l ≤ M.lo w → M.hi w ≤ u → M.lo w = l ∧ M.hi w = u

/-- Reducing to any exact cover preserves the intrinsic set of tight pairs.
Using ordered pairs makes this statement valid even at a nonpositive gap. -/
theorem minimal_iff (l u : ℝ) : M.MinimalReal l u ↔ M.MinimalRect l u := by
  constructor
  · rintro ⟨⟨r, hr, kr⟩, minimal⟩
    have aux : ∀ w ∈ M.domains, l ≤ M.lo w → M.hi w ≤ u →
        M.lo w = l ∧ M.hi w = u := by
      intro w hw h k
      obtain ⟨s, _, _, hs, ks⟩ := M.rectangle_attained hw
      rw [← hs] at h
      rw [← ks] at k
      rw [← hs, ← ks]
      exact minimal s h k
    obtain ⟨w, hw, h, k⟩ := M.covered r
    rw [hr] at h
    rw [kr] at k
    exact ⟨⟨w, hw, aux w hw h k⟩, aux⟩
  · rintro ⟨⟨w, hw, h, k⟩, minimal⟩
    obtain ⟨r, _, _, hr, kr⟩ := M.rectangle_attained hw
    refine ⟨⟨r, hr.trans h, kr.trans k⟩, ?_⟩
    intro s hs ks
    obtain ⟨v, hv, hl, hu⟩ := M.covered s
    obtain ⟨hvl, hvu⟩ := minimal v hv (hs.trans hl) (hu.trans ks)
    exact ⟨le_antisymm (hl.trans_eq hvl) hs, le_antisymm ks (hvu.symm.le.trans hu)⟩

/-- A sharp lower bound witnessed by disjoint retained intervals and a matching
price list. The budget and validity of the list refer to the realizations. -/
theorem optimal_list (forced : ∀ r, M.left r < M.right r) :
    ∃ (S : Finset ℝ) (D : Finset W),
      (∀ r, ∃ t ∈ S, M.left r < t ∧ t < M.right r) ∧
      Piercing.Packing M.lo M.hi M.domains D ∧ S.card = D.card ∧
      S.card ≤ M.domains.card ∧
      (∀ T : Finset ℝ, (∀ r, ∃ t ∈ T, M.left r < t ∧ t < M.right r) → S.card ≤ T.card) ∧
      (∀ E, Piercing.Packing M.lo M.hi M.domains E → E.card ≤ D.card) := by
  obtain ⟨S, D, hs, hd, he⟩ := Piercing.exists_equal (M.forced_rectangles.mp forced)
  refine ⟨S, D, (M.hits_iff S).mpr hs, hd, he, he.le.trans (Finset.card_le_card hd.1), ?_, ?_⟩
  · intro T ht
    exact he.le.trans (Piercing.packing_le_hits hd ((M.hits_iff T).mp ht))
  · intro E hE
    exact (Piercing.packing_le_hits hE hs).trans_eq he

/-- Budget test at any strict signed tolerance below half the gap. -/
theorem budget_at_margin (δ : ℝ) (h : 2 * δ < M.gap) (n : ℕ) :
    (∃ S : Finset ℝ, (∀ r, ∃ t ∈ S, M.left r + δ < t ∧ t < M.right r - δ) ∧ S.card ≤ n) ↔
    ∀ D, Piercing.Packing (fun w => M.lo w + δ) (fun w => M.hi w - δ) M.domains D →
      D.card ≤ n := by
  have pos : ∀ w ∈ M.domains, M.lo w + δ < M.hi w - δ := by
    intro w hw
    have hw' : M.gap ≤ M.hi w - M.lo w := Finset.inf'_le _ hw
    linarith
  rw [← Piercing.budget_iff (l := fun w => M.lo w + δ)
      (u := fun w => M.hi w - δ) pos n]
  exact exists_congr fun S => and_congr (M.trimmed_hits_iff S δ) Iff.rfl

end LatticeStagePrices.Model
