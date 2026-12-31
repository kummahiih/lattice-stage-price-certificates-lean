module

public import LatticeStagePrices.Coloring
public import LatticeStagePrices.Reduction

/-!
# From boundary tables to finite price sets

The joint tests of a family of boundary tables describe an edge relation.
Filter their tagged certificates by nonemptiness on both sides. The resulting
cover has attained worst endpoints whenever the original edge scores do.
The sum of slot products therefore bounds the number of prices needed to
attain the optimal worst signed margin.
-/

@[expose] public section

namespace LatticeStagePrices.Transfer

open Coloring
open scoped Classical

noncomputable section

/-- The scored realization problem, without any given rectangle cover. -/
structure Scores (X Y R : Type*) where
  edge : X → Y → Prop
  realized : Nonempty R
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

variable {X Y I H : Type} {R : Type*} (P : H → Table X Y I)

def leftClasses [Fintype X] (c : Tagged P) : Finset X :=
  Finset.univ.filter fun x => LeftAccept (P c.1) x c.2.val

def rightClasses [Fintype Y] (c : Tagged P) : Finset Y :=
  Finset.univ.filter fun y => RightAccept (P c.1) y c.2.val

variable [Fintype X] [Fintype Y] [Fintype H] [Fintype I]
  [∀ h i, Fintype ((P h).Row i)] [∀ h i, Fintype ((P h).Slot i)]

/-- A tagged certificate contributes only if each local test can succeed. -/
def retained : Finset (Tagged P) :=
  Finset.univ.filter fun c => (leftClasses P c).Nonempty ∧ (rightClasses P c).Nonempty

theorem retained_bound :
    (retained P).card ≤
      ∑ h, ∏ i, (1 + Fintype.card ((P h).Slot i)) ^ Fintype.card ((P h).Slot i) :=
  (Finset.card_le_univ _).trans (tagged_bound P)

/-- Removing empty rectangles leaves the relation unchanged. -/
theorem retained_iff (x : X) (y : Y) :
    (∃ h, Joint (P h) x y) ↔
      ∃ c ∈ retained P, x ∈ leftClasses P c ∧ y ∈ rightClasses P c := by
  rw [tagged_iff]
  constructor
  · rintro ⟨c, hl, hr⟩
    have hx : x ∈ leftClasses P c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩
    have hy : y ∈ rightClasses P c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx⟩, ⟨y, hy⟩⟩, hx, hy⟩
  · rintro ⟨c, _, hx, hy⟩
    exact ⟨c, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2⟩

variable (D : Scores X Y R)
  (exact_cover : ∀ x y, D.edge x y ↔ ∃ h, Joint (P h) x y)

/-- Construct the attained rectangle model from local tables. -/
def model : Model X Y R (Tagged P) where
  edge := D.edge
  domains := retained P
  active := by
    obtain ⟨r⟩ := D.realized
    obtain ⟨c, hc, _⟩ := (retained_iff P _ _).mp ((exact_cover _ _).mp (D.valid r))
    exact ⟨c, hc⟩
  A := leftClasses P
  B := rightClasses P
  A_nonempty := fun _ hc => (Finset.mem_filter.mp hc).2.1
  B_nonempty := fun _ hc => (Finset.mem_filter.mp hc).2.2
  cover := fun x y => (exact_cover x y).trans (retained_iff P x y)
  x := D.x
  y := D.y
  valid := D.valid
  left := D.left
  right := D.right
  a := D.a
  b := D.b
  left_bound := D.left_bound
  right_bound := D.right_bound
  attains := D.attains

include exact_cover

/-- A bounded list attains half the joint gap. Every nonempty competing
list, of any size, has a realization where it does no better. -/
theorem optimal_prices :
    ∃ (g : ℝ) (S : Finset ℝ) (hS : S.Nonempty),
      S.card ≤ (∑ h, ∏ i, (1 + Fintype.card ((P h).Slot i)) ^ Fintype.card ((P h).Slot i)) ∧
      IsLeast (Set.range (fun r => D.right r - D.left r)) g ∧
      IsLeast (Set.range (fun r => bestMargin S hS (D.left r) (D.right r))) (g / 2) ∧
      ∀ (T : Finset ℝ) (hT : T.Nonempty), ∃ r, bestMargin T hT (D.left r) (D.right r) ≤ g / 2 := by
  let M := model P D exact_cover
  refine ⟨M.gap, M.midpoints, M.midpoint_nonempty,
    M.midpoint_card.trans (retained_bound P), M.joint_gap, ?_, ?_⟩
  · rw [← M.midpoint_optimal]
    exact M.clearance_reduction _ _
  · intro T hT
    obtain ⟨r, hr⟩ := (M.clearance_reduction T hT).1
    exact ⟨r, hr.trans_le (M.clearance_le_half T hT)⟩

/-- Strictness in every realization implies a price set bounded solely
by the numbers of slots in the candidate boundary tables. -/
theorem finite_prices (forced : ∀ r, D.left r < D.right r) :
    ∃ S : Finset ℝ,
      S.card ≤ (∑ h, ∏ i, (1 + Fintype.card ((P h).Slot i)) ^ Fintype.card ((P h).Slot i)) ∧
      ∀ r, ∃ t ∈ S, D.left r < t ∧ t < D.right r := by
  obtain ⟨S, hS, hit⟩ := (model P D exact_cover).finite_prices forced
  exact ⟨S, hS.trans (retained_bound P), hit⟩

end

end LatticeStagePrices.Transfer
