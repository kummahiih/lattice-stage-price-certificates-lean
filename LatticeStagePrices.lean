module

public import LatticeStagePrices.Stage
public import LatticeStagePrices.Selection
public import LatticeStagePrices.Threshold
public import LatticeStagePrices.Transfer
public import LatticeStagePrices.Obstruction
public import LatticeStagePrices.Closed
public import LatticeStagePrices.Subgroups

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

/-- A lower certificate consists entirely of feasible edges, with a failed
strict cross test on every pair. It characterizes the budget exactly. -/
theorem obstruction_budget [Fintype X] [Fintype Y]
    (h : ∀ r, Stage.Secants rank (cost r) x (M.left r) (M.right r))
    (forced : ∀ r, ∃ t, ∀ z, z ≠ x → Stage.score rank (cost r) t x < Stage.score rank (cost r) t z)
    (n : ℕ) :
    (∃ S : Finset ℝ, Exposes rank cost x S ∧ S.card ≤ n) ↔
      ∀ D, Threshold.Obstruction M.edge M.a M.b D → D.card ≤ n := by
  have pos : ∀ i j, M.edge i j → M.a i < M.b j := by
    intro i j hij
    obtain ⟨r, _, _, hl, hu⟩ := M.attains i j hij
    rw [← hl, ← hu]
    exact (Stage.exposed_iff (h r)).mp (forced r)
  exact (M.exposing_budget h n).trans (Threshold.cover_iff_obstructions pos n)

/-- Budget for strict exposure with the largest possible worst clearance.
The left side uses the actual realized endpoints and the original scores.
The right side only tests the reduced, closed intervals. -/
theorem optimal_exposing_budget
    (h : ∀ r, Stage.Secants rank (cost r) x (M.left r) (M.right r))
    (forced : ∀ r, ∃ t, ∀ z, z ≠ x → Stage.score rank (cost r) t x < Stage.score rank (cost r) t z)
    (n : ℕ) :
    (∃ (S : Finset ℝ) (hS : S.Nonempty), Exposes rank cost x S ∧
      IsLeast (Set.range (fun r => bestMargin S hS (M.left r) (M.right r))) (M.gap / 2) ∧
      S.card ≤ n) ↔
      ∀ D, Closed.Packing (fun w => M.lo w + M.gap / 2)
        (fun w => M.hi w - M.gap / 2) M.domains D → D.card ≤ n := by
  rw [← M.optimal_budget n]
  constructor
  · rintro ⟨S, hS, _, least, size⟩
    exact ⟨S, hS, (M.clearance_reduction S hS).unique least, size⟩
  · rintro ⟨S, hS, eq, size⟩
    have pos := M.forced_iff.mp (fun r => (Stage.exposed_iff (h r)).mp (forced r))
    have hit := (M.clearance_pos_iff S hS).mp (eq.symm ▸ half_pos pos)
    refine ⟨S, hS, ?_, eq ▸ M.clearance_reduction S hS, size⟩
    intro r
    obtain ⟨t, ht, ht'⟩ := hit r
    exact ⟨t, ht, (Stage.unique_iff (h r) t).mpr ht'⟩

end LatticeStagePrices.Model

namespace LatticeStagePrices.Subgroups

/-- Subgroup bound for a single list that both exposes the stage throughout
the family and maximizes worst signed clearance. The secant laws, edge
interpretation and joint attainment are explicit application hypotheses. -/
theorem exposing_prices {h : ℕ} {X Y K Q : Type} {P : Level h → Type}
    {R L : Type*} [Lattice L] [Fintype X] [Fintype Y] [Fintype K] [∀ j, Fintype (P j)]
    (D : Data X Y h P Q) (G : K → Boundary h) (V : Transfer.Scores X Y R)
    (covers : Covers D G) (edges : ∀ i j, V.edge i j ↔ Matching D i j)
    {rank : L → ℝ} {cost : R → L → ℝ} {x : L}
    (sec : ∀ r, Stage.Secants rank (cost r) x (V.left r) (V.right r))
    (forced : ∀ r, ∃ t, ∀ z, z ≠ x → Stage.score rank (cost r) t x < Stage.score rank (cost r) t z) :
    ∃ (g : ℝ) (S : Finset ℝ) (hS : S.Nonempty),
      S.card ≤ bound G ∧ Model.Exposes rank cost x S ∧
      IsLeast (Set.range (fun r => V.right r - V.left r)) g ∧
      IsLeast (Set.range (fun r => bestMargin S hS (V.left r) (V.right r))) (g / 2) ∧
      ∀ (T : Finset ℝ) (hT : T.Nonempty), ∃ r, bestMargin T hT (V.left r) (V.right r) ≤ g / 2 := by
  obtain ⟨g, S, hS, size, width, margin, best⟩ := optimal_prices D G V covers edges
  refine ⟨g, S, hS, size, ?_, width, margin, best⟩
  have pos : 0 < g := by
    obtain ⟨r, hr⟩ := width.1
    rw [← hr]
    exact sub_pos.mpr ((Stage.exposed_iff (sec r)).mp (forced r))
  intro r
  have good : 0 < bestMargin S hS (V.left r) (V.right r) :=
    (half_pos pos).trans_le (margin.2 (Set.mem_range_self r))
  obtain ⟨t, ht, ht'⟩ := (bestMargin_gt_iff S hS _ _ 0).mp good
  refine ⟨t, ht, (Stage.unique_iff (sec r) t).mpr ?_⟩
  simpa only [add_zero, sub_zero] using ht'

end LatticeStagePrices.Subgroups
