module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# Attained rectangles and exposing prices

A realization gives an edge between two classes. Left and right scores bound
its endpoints from the inside. On each edge a realization attains both bounds.
A finite exact rectangle cover then suffices for every interval-monotone
objective, even if the set of realizations itself is infinite.

The assumptions about edges and realizations are explicit. In a geometric
application they require a separate proof of compatibility and attainment.
-/

@[expose] public section

namespace LatticeStagePrices

noncomputable section

/-- An exact cover of a nonempty relation, with independently optimized
endpoints that can be attained together on every edge. Only indices in
`domains` are retained. The other indices can have empty sides. -/
structure Model (X Y R W : Type*) where
  edge : X → Y → Prop
  domains : Finset W
  active : domains.Nonempty
  A : W → Finset X
  B : W → Finset Y
  A_nonempty : ∀ w ∈ domains, (A w).Nonempty
  B_nonempty : ∀ w ∈ domains, (B w).Nonempty
  cover : ∀ i j, edge i j ↔ ∃ w ∈ domains, i ∈ A w ∧ j ∈ B w
  x : R → X
  y : R → Y
  valid : ∀ r, edge (x r) (y r)
  left : R → ℝ
  right : R → ℝ
  a : X → ℝ
  b : Y → ℝ
  left_bound : ∀ r, left r ≤ a (x r)
  right_bound : ∀ r, b (y r) ≤ right r
  attains : ∀ i j, edge i j →
    ∃ r, x r = i ∧ y r = j ∧ left r = a i ∧ right r = b j

/-- Signed distance from the nearer endpoint, positive exactly for strict exposure. -/
def signedMargin (l u t : ℝ) : ℝ := min (t - l) (u - t)

/-- The best signed margin offered by a nonempty finite set of prices. -/
def bestMargin (S : Finset ℝ) (hS : S.Nonempty) (l u : ℝ) : ℝ :=
  S.sup' hS (signedMargin l u)

theorem signedMargin_le_half (l u t : ℝ) : signedMargin l u t ≤ (u - l) / 2 := by
  unfold signedMargin
  rcases le_total (t - l) (u - t) with h | h
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

theorem signedMargin_midpoint (l u : ℝ) :
    signedMargin l u ((l + u) / 2) = (u - l) / 2 := by
  unfold signedMargin
  rw [min_eq_left (by linarith)]
  linarith

theorem bestMargin_mono (S : Finset ℝ) (hS : S.Nonempty) {l u l' u' : ℝ}
    (hl : l' ≤ l) (hu : u ≤ u') :
    bestMargin S hS l u ≤ bestMargin S hS l' u' := by
  apply Finset.sup'_mono_fun
  intro t _
  exact min_le_min (sub_le_sub_left hl t) (sub_le_sub_right hu t)

theorem bestMargin_le_half (S : Finset ℝ) (hS : S.Nonempty) (l u : ℝ) :
    bestMargin S hS l u ≤ (u - l) / 2 :=
  Finset.sup'_le hS _ fun t _ => signedMargin_le_half l u t

theorem bestMargin_gt_iff (S : Finset ℝ) (hS : S.Nonempty) (l u δ : ℝ) :
    δ < bestMargin S hS l u ↔ ∃ t ∈ S, l + δ < t ∧ t < u - δ := by
  unfold bestMargin
  rw [Finset.lt_sup'_iff]
  apply exists_congr
  intro t
  apply and_congr_right
  intro _
  unfold signedMargin
  rw [lt_min_iff]
  constructor <;> intro h <;> constructor <;> linarith

namespace Model

variable {X Y R W : Type*} (M : Model X Y R W)

/-- The latest opening of a rectangle. Its value off the cover is unused. -/
def lo (w : W) : ℝ :=
  if h : (M.A w).Nonempty then (M.A w).sup' h M.a else 0

/-- The earliest closing of a rectangle. Its value off the cover is unused. -/
def hi (w : W) : ℝ :=
  if h : (M.B w).Nonempty then (M.B w).inf' h M.b else 0

theorem lo_eq {w : W} (hw : w ∈ M.domains) :
    M.lo w = (M.A w).sup' (M.A_nonempty w hw) M.a :=
  dite_eq_left (M.A_nonempty w hw)

theorem hi_eq {w : W} (hw : w ∈ M.domains) :
    M.hi w = (M.B w).inf' (M.B_nonempty w hw) M.b :=
  dite_eq_left (M.B_nonempty w hw)

/-- The adverse endpoints of a rectangle belong to one and the same realization. -/
theorem rectangle_attained {w : W} (hw : w ∈ M.domains) :
    ∃ r, M.x r ∈ M.A w ∧ M.y r ∈ M.B w ∧ M.left r = M.lo w ∧ M.right r = M.hi w := by
  obtain ⟨i, hi, ei⟩ := Finset.exists_mem_eq_sup' (M.A_nonempty w hw) M.a
  obtain ⟨j, hj, ej⟩ := Finset.exists_mem_eq_inf' (M.B_nonempty w hw) M.b
  have he := (M.cover i j).mpr ⟨w, hw, hi, hj⟩
  obtain ⟨r, hx, hy, hl, hu⟩ := M.attains i j he
  exact ⟨r, hx.symm ▸ hi, hy.symm ▸ hj,
    hl.trans ((M.lo_eq hw).trans ei).symm, hu.trans ((M.hi_eq hw).trans ej).symm⟩

theorem rectangle_bounds {w : W} (hw : w ∈ M.domains) {r : R}
    (hx : M.x r ∈ M.A w) (hy : M.y r ∈ M.B w) :
    M.left r ≤ M.lo w ∧ M.hi w ≤ M.right r := by
  rw [M.lo_eq hw, M.hi_eq hw]
  exact ⟨(M.left_bound r).trans (Finset.le_sup' M.a hx),
    (Finset.inf'_le M.b hy).trans (M.right_bound r)⟩

theorem covered (r : R) :
    ∃ w ∈ M.domains, M.left r ≤ M.lo w ∧ M.hi w ≤ M.right r := by
  obtain ⟨w, hw, hx, hy⟩ := (M.cover _ _).mp (M.valid r)
  exact ⟨w, hw, M.rectangle_bounds hw hx hy⟩

/-- Taking the worst case commutes with reduction to the rectangle endpoints
for every objective increasing under enlargement of the endpoint pair. -/
theorem reduction (F : ℝ → ℝ → ℝ)
    (mono : ∀ {l u l' u'}, l' ≤ l → u ≤ u' → F l u ≤ F l' u') :
    IsLeast (Set.range (fun r => F (M.left r) (M.right r)))
      (M.domains.inf' M.active (fun w => F (M.lo w) (M.hi w))) := by
  constructor
  · obtain ⟨w, hw, ew⟩ :=
      Finset.exists_mem_eq_inf' M.active (fun w => F (M.lo w) (M.hi w))
    obtain ⟨r, _, _, hl, hu⟩ := M.rectangle_attained hw
    exact ⟨r, (congrArg₂ F hl hu).trans ew.symm⟩
  · rintro _ ⟨r, rfl⟩
    obtain ⟨w, hw, hl, hu⟩ := M.covered r
    exact (Finset.inf'_le (fun w => F (M.lo w) (M.hi w)) hw).trans (mono hl hu)

/-- Minimum width over the retained rectangles. No positivity is assumed. -/
def gap : ℝ := M.domains.inf' M.active (fun w => M.hi w - M.lo w)

/-- The minimum over rectangles is the attained joint gap over realizations. -/
theorem joint_gap :
    IsLeast (Set.range (fun r => M.right r - M.left r)) M.gap :=
  M.reduction (fun l u => u - l) (fun hl hu => sub_le_sub hu hl)

theorem forced_rectangles :
    (∀ r, M.left r < M.right r) ↔ ∀ w ∈ M.domains, M.lo w < M.hi w := by
  constructor
  · intro h w hw
    obtain ⟨r, _, _, hl, hu⟩ := M.rectangle_attained hw
    rw [← hl, ← hu]
    exact h r
  · intro h r
    obtain ⟨w, hw, hl, hu⟩ := M.covered r
    exact lt_of_le_of_lt hl ((h w hw).trans_le hu)

theorem forced_iff : (∀ r, M.left r < M.right r) ↔ 0 < M.gap := by
  rw [M.forced_rectangles, gap, Finset.lt_inf'_iff]
  simp only [sub_pos]

/-- Exact reduction for every finite list, including the empty list, and
any signed trim. Open endpoints exclude ties. -/
theorem trimmed_hits_iff (S : Finset ℝ) (δ : ℝ) :
    (∀ r, ∃ t ∈ S, M.left r + δ < t ∧ t < M.right r - δ) ↔
      ∀ w ∈ M.domains, ∃ t ∈ S, M.lo w + δ < t ∧ t < M.hi w - δ := by
  constructor
  · intro h w hw
    obtain ⟨r, _, _, hl, hu⟩ := M.rectangle_attained hw
    rw [← hl, ← hu]
    exact h r
  · intro h r
    obtain ⟨w, hw, hl, hu⟩ := M.covered r
    obtain ⟨t, ht, h₁, h₂⟩ := h w hw
    exact ⟨t, ht, lt_of_le_of_lt (by linarith) h₁, h₂.trans_le (by linarith)⟩

theorem hits_iff (S : Finset ℝ) :
    (∀ r, ∃ t ∈ S, M.left r < t ∧ t < M.right r) ↔
      ∀ w ∈ M.domains, ∃ t ∈ S, M.lo w < t ∧ t < M.hi w := by
  simpa only [add_zero, sub_zero] using M.trimmed_hits_iff S 0

/-- First let each realization choose its best price, then take the worst
realization. The displayed definition uses only the reduced finite data. -/
def clearance (S : Finset ℝ) (hS : S.Nonempty) : ℝ :=
  M.domains.inf' M.active (fun w => bestMargin S hS (M.lo w) (M.hi w))

theorem clearance_reduction (S : Finset ℝ) (hS : S.Nonempty) :
    IsLeast (Set.range (fun r => bestMargin S hS (M.left r) (M.right r)))
      (M.clearance S hS) :=
  M.reduction (bestMargin S hS) (fun hl hu => bestMargin_mono S hS hl hu)

theorem clearance_gt_iff (S : Finset ℝ) (hS : S.Nonempty) (δ : ℝ) :
    δ < M.clearance S hS ↔
      ∀ r, ∃ t ∈ S, M.left r + δ < t ∧ t < M.right r - δ := by
  rw [M.trimmed_hits_iff, clearance, Finset.lt_inf'_iff]
  simp only [bestMargin_gt_iff]

theorem clearance_pos_iff (S : Finset ℝ) (hS : S.Nonempty) :
    0 < M.clearance S hS ↔ ∀ r, ∃ t ∈ S, M.left r < t ∧ t < M.right r := by
  simpa only [add_zero, sub_zero] using M.clearance_gt_iff S hS 0

/-- The upper bound applies even if some proposed intervals are reversed. -/
theorem clearance_le_half (S : Finset ℝ) (hS : S.Nonempty) :
    M.clearance S hS ≤ M.gap / 2 := by
  obtain ⟨r, hr⟩ := M.joint_gap.1
  have h := (M.clearance_reduction S hS).2 (Set.mem_range_self r)
  exact h.trans ((bestMargin_le_half S hS (M.left r) (M.right r)).trans_eq
    (congrArg (fun z : ℝ => z / 2) hr))

/-- Coincident midpoints are stored only once. -/
def midpoints : Finset ℝ := M.domains.image (fun w => (M.lo w + M.hi w) / 2)

theorem midpoint_nonempty : M.midpoints.Nonempty := M.active.image _

theorem midpoint_card : M.midpoints.card ≤ M.domains.card := Finset.card_image_le

/-- The unrestricted optimal signed clearance is attained with at most
one price per retained rectangle. -/
theorem midpoint_optimal : M.clearance M.midpoints M.midpoint_nonempty = M.gap / 2 := by
  apply le_antisymm (M.clearance_le_half _ _)
  apply Finset.le_inf'
  intro w hw
  have hgap : M.gap ≤ M.hi w - M.lo w := Finset.inf'_le _ hw
  have hm : (M.lo w + M.hi w) / 2 ∈ M.midpoints :=
    Finset.mem_image.mpr ⟨w, hw, rfl⟩
  calc
    M.gap / 2 ≤ (M.hi w - M.lo w) / 2 := by linarith
    _ = signedMargin (M.lo w) (M.hi w) ((M.lo w + M.hi w) / 2) :=
      (signedMargin_midpoint _ _).symm
    _ ≤ bestMargin M.midpoints M.midpoint_nonempty (M.lo w) (M.hi w) :=
      Finset.le_sup' _ hm

theorem finite_prices (h : ∀ r, M.left r < M.right r) :
    ∃ S : Finset ℝ, S.card ≤ M.domains.card ∧
      ∀ r, ∃ t ∈ S, M.left r < t ∧ t < M.right r := by
  refine ⟨M.midpoints, M.midpoint_card, (M.clearance_pos_iff _ M.midpoint_nonempty).mp ?_⟩
  rw [M.midpoint_optimal]
  exact half_pos (M.forced_iff.mp h)

end Model

end

end LatticeStagePrices
