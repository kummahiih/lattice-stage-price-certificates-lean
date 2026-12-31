module

public import LatticeStagePrices.Stage
public import LatticeStagePrices.Selection
public import LatticeStagePrices.Threshold
public import LatticeStagePrices.Transfer

/-!
# From a family of submodular costs to a finite price budget

These statements use one observation lattice, as in the application to a fixed
rational coordinate space. Each realization may have its own cost. The ordered
and endpoint hypotheses are explicit. The Euclidean specialization is in the paper.
-/

@[expose] public section

namespace LatticeStagePrices.Model

variable {X Y R W L : Type*} [Lattice L] (M : Model X Y R W)
  {rank : L → ℝ} {cost : R → L → ℝ} {x : L}

/-- An exposing price may depend on the realization, but the list cannot. -/
def Exposes (rank : L → ℝ) (cost : R → L → ℝ) (x : L) (S : Finset ℝ) : Prop :=
  ∀ r, ∃ t ∈ S, ∀ z, z ≠ x → Stage.score rank (cost r) t x < Stage.score rank (cost r) t z

/-- An edge and its optimized endpoints suffice for the exact list test. -/
theorem exposes_iff_edges (h : ∀ r, Stage.Secants rank (cost r) x (M.left r) (M.right r))
    (S : Finset ℝ) : Exposes rank cost x S ↔ Threshold.Hits M.edge M.a M.b S := by
  constructor
  · intro ok i j hij
    obtain ⟨r, _, _, hl, hu⟩ := M.attains i j hij
    obtain ⟨t, ht, best⟩ := ok r
    have inside := (Stage.unique_iff (h r) t).mp best
    rw [hl, hu] at inside
    exact ⟨t, ht, inside⟩
  · intro ok r
    obtain ⟨t, ht, hl, hu⟩ := ok _ _ (M.valid r)
    exact ⟨t, ht, (Stage.unique_iff (h r) t).mpr
      ⟨lt_of_le_of_lt (M.left_bound r) hl, hu.trans_le (M.right_bound r)⟩⟩

/-- Exact budget test by rectangles permitted to contain nonedges. -/
theorem exposing_budget [Fintype X] [Fintype Y]
    (h : ∀ r, Stage.Secants rank (cost r) x (M.left r) (M.right r)) (n : ℕ) :
    (∃ S : Finset ℝ, Exposes rank cost x S ∧ S.card ≤ n) ↔
      ∃ (A : Fin n → Finset X) (B : Fin n → Finset Y),
        (∀ i j, M.edge i j → ∃ k, i ∈ A k ∧ j ∈ B k) ∧
        (∀ k, ∀ i ∈ A k, ∀ j ∈ B k, M.a i < M.b j) := by
  simp only [M.exposes_iff_edges h]
  exact Threshold.budget_iff n

/-- A shortest exposing list with a matching disjointness witness. -/
theorem shortest_exposing_list
    (h : ∀ r, Stage.Secants rank (cost r) x (M.left r) (M.right r))
    (forced : ∀ r, ∃ t, ∀ z, z ≠ x →
      Stage.score rank (cost r) t x < Stage.score rank (cost r) t z) :
    ∃ (S : Finset ℝ) (D : Finset W),
      Exposes rank cost x S ∧ Piercing.Packing M.lo M.hi M.domains D ∧
      S.card = D.card ∧ S.card ≤ M.domains.card ∧
      (∀ T, Exposes rank cost x T → S.card ≤ T.card) ∧
      (∀ E, Piercing.Packing M.lo M.hi M.domains E → E.card ≤ D.card) := by
  have pos : ∀ r, M.left r < M.right r := fun r => (Stage.exposed_iff (h r)).mp (forced r)
  obtain ⟨S, D, ok, pack, eq, size, small, large⟩ := M.optimal_list pos
  refine ⟨S, D, ?_, pack, eq, size, ?_, large⟩
  · intro r
    obtain ⟨t, ht, ht'⟩ := ok r
    exact ⟨t, ht, (Stage.unique_iff (h r) t).mpr ht'⟩
  · intro T ht
    apply small
    intro r
    obtain ⟨t, mem, win⟩ := ht r
    exact ⟨t, mem, (Stage.unique_iff (h r) t).mp win⟩

end LatticeStagePrices.Model
