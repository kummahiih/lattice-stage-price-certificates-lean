module

public import LatticeStagePrices.Threshold
public import LatticeStagePrices.Piercing
public import Mathlib.Data.Fintype.Prod

/-!
# An exact lower certificate for the price budget

Rows and columns are scored separately. A list has to hit the edges, but a
single price also covers any nonedge that passes both of its local tests.
A fooling set must therefore fail a cross test in the threshold relation
itself. The interval theorem makes this lower bound attainable.
-/

@[expose] public section

namespace LatticeStagePrices.Threshold

variable {X Y : Type*} {edge : X → Y → Prop} {a : X → ℝ} {b : Y → ℝ}

/-- The two edges fail at least one cross test. Equality already prevents
a common strict price. -/
def Conflict (a : X → ℝ) (b : Y → ℝ) (e f : X × Y) : Prop :=
  b e.2 ≤ a f.1 ∨ b f.2 ≤ a e.1

/-- All members are required edges, and each pair conflicts. -/
def Obstruction (edge : X → Y → Prop) (a : X → ℝ) (b : Y → ℝ)
    (D : Finset (X × Y)) : Prop :=
  (∀ e ∈ D, edge e.1 e.2) ∧ (D : Set (X × Y)).Pairwise (Conflict a b)

/-- A cross failure is precisely disjointness of two nonempty open price intervals. -/
theorem conflict_iff {e f : X × Y} (he : a e.1 < b e.2) (hf : a f.1 < b f.2) :
    Conflict a b e f ↔ Disjoint (Set.Ioo (a e.1) (b e.2)) (Set.Ioo (a f.1) (b f.2)) := by
  constructor
  · intro h
    apply Set.disjoint_left.mpr
    intro t ht hu
    rcases h with h | h
    · exact (ht.2.trans_le h).not_ge hu.1.le
    · exact (hu.2.trans_le h).not_ge ht.1.le
  · intro h
    by_cases h₁ : b e.2 ≤ a f.1
    · exact Or.inl h₁
    by_cases h₂ : b f.2 ≤ a e.1
    · exact Or.inr h₂
    have gap : max (a e.1) (a f.1) < min (b e.2) (b f.2) :=
      max_lt (lt_min he (lt_of_not_ge h₂)) (lt_min (lt_of_not_ge h₁) hf)
    obtain ⟨t, hl, hu⟩ := exists_between gap
    have ht : t ∈ Set.Ioo (a e.1) (b e.2) := ⟨(max_lt_iff.mp hl).1, (lt_min_iff.mp hu).1⟩
    exact False.elim (Set.disjoint_left.mp h ht ⟨(max_lt_iff.mp hl).2, (lt_min_iff.mp hu).2⟩)

variable [Fintype X] [Fintype Y]

/-- Every obstruction has at most n edges if and only if n prices suffice. -/
theorem obstruction_budget (pos : ∀ x y, edge x y → a x < b y) (n : ℕ) :
    (∃ S : Finset ℝ, Hits edge a b S ∧ S.card ≤ n) ↔
      ∀ D, Obstruction edge a b D → D.card ≤ n := by
  classical
  let E := Finset.univ.filter (fun e : X × Y => edge e.1 e.2)
  let l := fun e : X × Y => a e.1
  let u := fun e : X × Y => b e.2
  have mem (e : X × Y) : e ∈ E ↔ edge e.1 e.2 := by simp [E]
  have hpos : ∀ e ∈ E, l e < u e := fun e h => pos _ _ ((mem e).mp h)
  have hits (S : Finset ℝ) : Hits edge a b S ↔ Piercing.Hits l u E S :=
    ⟨fun h e he => h _ _ ((mem e).mp he), fun h x y he => h (x,y) ((mem _).mpr he)⟩
  have packs (D : Finset (X × Y)) : Obstruction edge a b D ↔ Piercing.Packing l u E D := by
    constructor
    · rintro ⟨he, h⟩
      refine ⟨fun {e} hh => (mem e).mpr (he e hh), ?_⟩
      intro e he' f hf' hne
      exact (conflict_iff (pos _ _ (he e he')) (pos _ _ (he f hf'))).mp (h he' hf' hne)
    · rintro ⟨he, h⟩
      refine ⟨fun e hh => (mem e).mp (he hh), ?_⟩
      intro e he' f hf' hne
      exact (conflict_iff (a := a) (b := b) (e := e) (f := f)
        (hpos _ (he he')) (hpos _ (he hf'))).mpr (h he' hf' hne)
  simp_rw [hits, packs]
  exact Piercing.budget_iff hpos n

/-- The same dual certificate tests a cover allowed to include nonedges
only where the strict threshold permits them. -/
theorem cover_iff_obstructions (pos : ∀ x y, edge x y → a x < b y) (n : ℕ) :
    (∃ (A : Fin n → Finset X) (B : Fin n → Finset Y),
        (∀ x y, edge x y → ∃ i, x ∈ A i ∧ y ∈ B i) ∧
        (∀ i, ∀ x ∈ A i, ∀ y ∈ B i, a x < b y)) ↔
      ∀ D, Obstruction edge a b D → D.card ≤ n :=
  (budget_iff n).symm.trans (obstruction_budget pos n)

end LatticeStagePrices.Threshold
