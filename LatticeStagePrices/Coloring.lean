module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
Independent tests for a finite collection of levels of a boundary table.

At level `i`, the left side sends each probe to a slot. The right side
supplies a report at every slot. A report may itself be an entire row
indexed by right probes. The local predicates can couple all levels.
For subgroup tables the slots are subgroups of a fixed order and each local
predicate requires a *single* identification of the whole boundary.
The construction of those predicates from groups is outside this module.
-/

@[expose] public section

namespace LatticeStagePrices.Coloring

open scoped Classical

variable {X Y I : Type}

/-- The row alphabet at each level lists all distinct required reports.
Surjectivity rules out unused names, and injectivity rules out synonyms. -/
structure Table (X Y I : Type) where
  Probe : I → Type
  Slot : I → Type
  Row : I → Type
  Report : Type
  label : ∀ i, Probe i → Row i
  value : ∀ i, Row i → Report
  onto : ∀ i, Function.Surjective (label i)
  distinct : ∀ i, Function.Injective (value i)
  left : X → (∀ i, Probe i → Slot i) → Prop
  right : Y → (∀ i, Slot i → Report) → Prop

variable (T : Table X Y I)

/-- Joint realizability before adding any colors. -/
def Joint (x : X) (y : Y) : Prop :=
  ∃ a b, T.left x a ∧ T.right y b ∧
    ∀ i p, b i (a i p) = T.value i (T.label i p)

/-- A missing color puts no constraint on the right report. -/
abbrev Palette := ∀ i, T.Slot i → Option (T.Row i)

/-- A left witness sees its required color at every occupied slot. -/
def LeftAccept (x : X) (c : Palette T) : Prop :=
  ∃ a, T.left x a ∧ ∀ i p, c i (a i p) = some (T.label i p)

/-- A right witness satisfies every colored slot, simultaneously. -/
def RightAccept (y : Y) (c : Palette T) : Prop :=
  ∃ b, T.right y b ∧ ∀ i s r, c i s = some r → b i s = T.value i r

/-- Each occupied slot has a unique required row. We color just those slots. -/
theorem joint_iff (x : X) (y : Y) :
    Joint T x y ↔ ∃ c, LeftAccept T x c ∧ RightAccept T y c := by
  constructor
  · rintro ⟨a, b, ha, hb, agree⟩
    let c : Palette T := fun i s =>
      if h : ∃ p, a i p = s then some (T.label i h.choose) else none
    refine ⟨c, ⟨a, ha, ?_⟩, ⟨b, hb, ?_⟩⟩
    · intro i p
      have h : ∃ q, a i q = a i p := ⟨p, rfl⟩
      dsimp only [c]
      rw [dite_eq_left h]
      apply congrArg some
      apply T.distinct i
      rw [← agree, ← agree, h.choose_spec]
    · intro i s r h
      dsimp only [c] at h
      split at h
      · rename_i occupied
        rw [← Option.some.inj h, ← agree, occupied.choose_spec]
      · cases h
  · rintro ⟨c, ⟨a, ha, hl⟩, ⟨b, hb, hr⟩⟩
    exact ⟨a, b, ha, hb, fun i p => hr i _ _ (hl i p)⟩

/-- A boundary candidate is discarded if a level has too few slots. -/
def Fits : Prop := ∀ i, Nonempty (T.Row i ↪ T.Slot i)

/-- Feasibility of even one left test forces an injection at each level. -/
theorem fits_of_left {x : X} {c : Palette T} (h : LeftAccept T x c) : Fits T := by
  obtain ⟨a, _, hl⟩ := h
  intro i
  let f := Function.surjInv (T.onto i)
  have read (r : T.Row i) : c i (a i (f r)) = some r := by
    rw [hl, Function.surjInv_eq (T.onto i)]
  refine ⟨⟨fun r => a i (f r), ?_⟩⟩
  intro r s e
  apply Option.some.inj
  exact (read r).symm.trans ((congrArg (c i) e).trans (read s))

/-- No certificate is allocated to a discarded candidate. -/
abbrev Code := {_c : Palette T // Fits T}

theorem certificate_iff (x : X) (y : Y) :
    Joint T x y ↔ ∃ c : Code T, LeftAccept T x c.val ∧ RightAccept T y c.val := by
  rw [joint_iff]
  exact ⟨fun ⟨c, l, r⟩ => ⟨⟨c, fits_of_left T l⟩, l, r⟩,
    fun ⟨c, l, r⟩ => ⟨c.val, l, r⟩⟩

section Counting

variable [Fintype I] [∀ i, Fintype (T.Row i)] [∀ i, Fintype (T.Slot i)]

/-- Cardinality before infeasible boundary candidates are discarded. -/
theorem palette_card :
    Fintype.card (Palette T) =
      ∏ i, (1 + Fintype.card (T.Row i)) ^ Fintype.card (T.Slot i) := by
  unfold Palette
  rw [Fintype.card_pi]
  apply Fintype.prod_congr
  intro i
  rw [Fintype.card_fun, Fintype.card_option, Nat.add_comm]

/-- The bound uses only the numbers of slots, even for an impossible table. -/
theorem code_bound :
    Fintype.card (Code T) ≤
      ∏ i, (1 + Fintype.card (T.Slot i)) ^ Fintype.card (T.Slot i) := by
  by_cases h : Fits T
  · apply le_trans (Fintype.card_subtype_le (fun _ : Palette T => Fits T))
    rw [palette_card]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
    intro i _
    exact Nat.pow_le_pow_left (Nat.add_le_add_left
      (Fintype.card_le_of_embedding (h i).some) 1) _
  · have empty : IsEmpty (Code T) := ⟨fun c => h c.property⟩
    rw [Fintype.card_eq_zero_iff.mpr empty]
    exact Nat.zero_le _

end Counting

variable {H : Type} (P : H → Table X Y I)

/-- The tag selects one common boundary type for both local tests. -/
abbrev Tagged := Σ h, Code (P h)

/-- The union over candidate boundary types has an exact rectangle cover. -/
theorem tagged_iff (x : X) (y : Y) :
    (∃ h, Joint (P h) x y) ↔
      ∃ c : Tagged P, LeftAccept (P c.1) x c.2.val ∧ RightAccept (P c.1) y c.2.val := by
  constructor
  · rintro ⟨h, e⟩
    obtain ⟨c, l, r⟩ := (certificate_iff (P h) x y).mp e
    exact ⟨⟨h, c⟩, l, r⟩
  · rintro ⟨⟨h, c⟩, l, r⟩
    exact ⟨h, (certificate_iff (P h) x y).mpr ⟨c, l, r⟩⟩

/-- Sum of the slot products over the candidate boundary types. -/
theorem tagged_bound [Fintype H] [Fintype I]
    [∀ h i, Fintype ((P h).Row i)] [∀ h i, Fintype ((P h).Slot i)] :
    Fintype.card (Tagged P) ≤
      ∑ h, ∏ i, (1 + Fintype.card ((P h).Slot i)) ^ Fintype.card ((P h).Slot i) := by
  unfold Tagged
  rw [Fintype.card_sigma]
  exact Finset.sum_le_sum fun h _ => code_bound (P h)

end LatticeStagePrices.Coloring
