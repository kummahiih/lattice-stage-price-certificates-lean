module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
The local price interval of an interior lattice element.

The extremal secants are assumed attained, so they also witness failure of
strict optimality at the endpoints. No finiteness of the ambient lattice or
integrality of the rank is needed once these hypotheses are supplied.
-/

@[expose] public section

namespace LatticeStagePrices.Stage

noncomputable section

variable {L : Type*} [Lattice L]

/-- Global laws for rank and cost, with the largest incoming and smallest
outgoing secants at `x`. Their witnesses imply that `x` is interior. -/
structure Secants (r C : L → ℝ) (x : L) (a b : ℝ) : Prop where
  strict : StrictMono r
  modular : ∀ u v, r u + r v = r (u ⊓ v) + r (u ⊔ v)
  submodular : ∀ u v, C (u ⊓ v) + C (u ⊔ v) ≤ C u + C v
  incoming : ∀ u, u < x → (C x - C u) / (r x - r u) ≤ a
  outgoing : ∀ v, x < v → b ≤ (C v - C x) / (r v - r x)
  attainIn : ∃ u, u < x ∧ a = (C x - C u) / (r x - r u)
  attainOut : ∃ v, x < v ∧ b = (C v - C x) / (r v - r x)

/-- Rank is rewarded at a real price per unit. -/
def score (r C : L → ℝ) (p : ℝ) (x : L) : ℝ := C x - p * r x

variable {r C : L → ℝ} {x : L} {a b : ℝ}

/-- The two terms separately charge rank lost below `x` and rank
gained above `x`. The bound holds even outside the price interval. -/
theorem margin (s : Secants r C x a b) (p : ℝ) (y : L) :
    (p - a) * (r x - r (x ⊓ y)) + (b - p) * (r (x ⊔ y) - r x) ≤
      score r C p y - score r C p x := by
  have lower : C x - C (x ⊓ y) ≤ a * (r x - r (x ⊓ y)) := by
    rcases lt_or_eq_of_le (inf_le_left : x ⊓ y ≤ x) with h | h
    · exact (div_le_iff₀ (sub_pos.mpr (s.strict h))).mp (s.incoming _ h)
    · simp [h]
  have upper : b * (r (x ⊔ y) - r x) ≤ C (x ⊔ y) - C x := by
    rcases lt_or_eq_of_le (le_sup_left : x ≤ x ⊔ y) with h | h
    · exact (le_div_iff₀ (sub_pos.mpr (s.strict h))).mp (s.outgoing _ h)
    · simp only [← h, sub_self, mul_zero, le_refl]
  have weight := congrArg (fun t => p * t) (s.modular x y)
  unfold score
  linarith only [lower, upper, weight, s.submodular x y]

/-- The closed interval describes optimality allowing ties. -/
theorem optimal_iff (s : Secants r C x a b) (p : ℝ) :
    (∀ y, score r C p x ≤ score r C p y) ↔ a ≤ p ∧ p ≤ b := by
  constructor
  · intro best
    obtain ⟨u, hu, ha⟩ := s.attainIn
    obtain ⟨v, hv, hb⟩ := s.attainOut
    rw [ha, hb, div_le_iff₀ (sub_pos.mpr (s.strict hu)),
      le_div_iff₀ (sub_pos.mpr (s.strict hv))]
    unfold score at best
    exact ⟨by linarith only [best u], by linarith only [best v]⟩
  · rintro ⟨left, right⟩ y
    apply sub_nonneg.mp
    apply le_trans _ (margin s p y)
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr (s.strict.monotone inf_le_left)))
      (mul_nonneg (sub_nonneg.mpr right) (sub_nonneg.mpr (s.strict.monotone le_sup_left)))

/-- Strict comparison with every other element holds exactly at the
interior prices. Both sides are false when the endpoint order is reversed. -/
theorem unique_iff (s : Secants r C x a b) (p : ℝ) :
    (∀ y, y ≠ x → score r C p x < score r C p y) ↔ a < p ∧ p < b := by
  constructor
  · intro best
    obtain ⟨u, hu, ha⟩ := s.attainIn
    obtain ⟨v, hv, hb⟩ := s.attainOut
    rw [ha, hb, div_lt_iff₀ (sub_pos.mpr (s.strict hu)),
      lt_div_iff₀ (sub_pos.mpr (s.strict hv))]
    unfold score at best
    exact ⟨by linarith only [best u hu.ne], by linarith only [best v hv.ne']⟩
  · rintro ⟨left, right⟩ y hy
    apply sub_pos.mp
    apply lt_of_lt_of_le _ (margin s p y)
    rcases lt_or_eq_of_le (inf_le_left : x ⊓ y ≤ x) with h | h
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr left) (sub_pos.mpr (s.strict h)))
        (mul_nonneg (sub_nonneg.mpr right.le) (sub_nonneg.mpr (s.strict.monotone le_sup_left)))
    · have hxy : x < y := lt_of_le_of_ne (inf_eq_left.mp h) hy.symm
      rw [h, sup_eq_right.mpr hxy.le, sub_self, mul_zero, zero_add]
      exact mul_pos (sub_pos.mpr right) (sub_pos.mpr (s.strict hxy))

/-- The stage admits a strictly exposing price precisely for a positive gap. -/
theorem exposed_iff (s : Secants r C x a b) :
    (∃ p, ∀ y, y ≠ x → score r C p x < score r C p y) ↔ a < b := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨left, right⟩ := (unique_iff s p).mp hp
    exact left.trans right
  · intro h
    obtain ⟨p, left, right⟩ := exists_between h
    exact ⟨p, (unique_iff s p).mpr ⟨left, right⟩⟩

end

end LatticeStagePrices.Stage
