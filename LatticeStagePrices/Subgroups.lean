module

public import LatticeStagePrices.Transfer
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Certificates for matching finite abelian boundary traces

The input records have actual subgroups as their traces. Rows of order one
or of full order have already been checked, since their intersections do
not depend on the identification. The remaining probes are indexed by order.
-/

@[expose] public section

namespace LatticeStagePrices.Subgroups

open Coloring
open scoped Classical

noncomputable section

/-- All representatives in a matching problem have the same order. -/
structure Boundary (h : ℕ) where
  carrier : Type
  [group : AddCommGroup carrier]
  [finite : Finite carrier]
  size : Nat.card carrier = h

attribute [instance] Boundary.group Boundary.finite

/-- Nontrivial proper divisors of the order, with no levels when h = 1. -/
abbrev Level (h : ℕ) := { j : Fin h // 1 < j.val ∧ j.val ∣ h }

variable {h : ℕ}

/-- A position is a subgroup of exactly the indicated order. -/
abbrev Slot (G : Boundary h) (j : Level h) :=
  { U : AddSubgroup G.carrier // Nat.card U = j.val.val }

/-- The two trace arrangements, indexed by records, and the prescribed table. -/
structure Data (X Y : Type) (h : ℕ) (P : Level h → Type) (Q : Type) where
  left : X → Boundary h
  right : Y → Boundary h
  A : ∀ x j, P j → Slot (left x) j
  B : ∀ y, Q → AddSubgroup (right y).carrier
  required : ∀ j, P j → Q → ℕ

variable {X Y K Q : Type} {P : Level h → Type} (D : Data X Y h P Q)

/-- A single isomorphism must realize every specified intersection order. -/
def Matching (x : X) (y : Y) : Prop :=
  ∃ σ : (D.left x).carrier ≃+ (D.right y).carrier, ∀ j p q,
    Nat.card ↥((D.A x j p).val.map σ.toAddMonoidHom ⊓ D.B y q) = D.required j p q

/-- Transporting both subgroups preserves their intersection order. -/
theorem transport {G L H : Type} [AddCommGroup G] [AddCommGroup L] [AddCommGroup H]
    (A : AddSubgroup G) (B : AddSubgroup L) (σ : G ≃+ L) (e : L ≃+ H) :
    Nat.card ↥(A.map (σ.trans e).toAddMonoidHom ⊓ B.map e.toAddMonoidHom) =
      Nat.card ↥(A.map σ.toAddMonoidHom ⊓ B) := by
  have eq : A.map (σ.trans e).toAddMonoidHom =
      (A.map σ.toAddMonoidHom).map e.toAddMonoidHom := by
    rw [AddSubgroup.map_map]
    rfl
  rw [eq, ← AddSubgroup.map_inf _ _ _ e.injective,
      AddSubgroup.card_map_of_injective e.injective]

/-- Every probe uses the same left identification, including across levels. -/
def place (G : Boundary h) (x : X) (e : (D.left x).carrier ≃+ G.carrier)
    (j : Level h) (p : P j) : Slot G j :=
  ⟨(D.A x j p).val.map e.toAddMonoidHom,
    (AddSubgroup.card_map_of_injective (f := e.toAddMonoidHom) e.injective).trans
      (D.A x j p).property⟩

/-- Right reports are computed by intersecting with the entire right arrangement. -/
def report (G : Boundary h) (y : Y) (e : (D.right y).carrier ≃+ G.carrier)
    (j : Level h) (U : Slot G j) (q : Q) : ℕ :=
  Nat.card ↥(U.val ⊓ (D.B y q).map e.toAddMonoidHom)

/-- Only distinct prescribed rows receive names. -/
def table (G : Boundary h) : Table X Y (Level h) where
  Probe := P
  Slot := Slot G
  Row j := Set.range (D.required j)
  Report := Q → ℕ
  label j := Set.rangeFactorization (D.required j)
  value _ := Subtype.val
  onto _ := Set.rangeFactorization_surjective
  distinct _ := Subtype.val_injective
  left x a := ∃ e, a = place D G x e
  right y b := ∃ e, b = report D G y e

variable (G : K → Boundary h)

/-- Every potential right boundary has an isomorphic representative in the list. -/
def Covers : Prop := ∀ y, ∃ k, Nonempty ((D.right y).carrier ≃+ (G k).carrier)

/-- The single identification of two arrangements is equivalent to independent
placements in one representative, with agreement on the required table. -/
theorem matching_iff (covers : Covers D G) (x : X) (y : Y) :
    Matching D x y ↔ ∃ k, Joint (table D (G k)) x y := by
  constructor
  · rintro ⟨σ, matchAll⟩
    obtain ⟨k, ⟨e⟩⟩ := covers y
    refine ⟨k, place D _ x (σ.trans e), report D _ y e, ⟨_, rfl⟩, ⟨_, rfl⟩, ?_⟩
    intro j p
    funext q
    exact (transport (D.A x j p).val (D.B y q) σ e).trans (matchAll j p q)
  · rintro ⟨k, a, b, ⟨l, rfl⟩, ⟨r, rfl⟩, agree⟩
    refine ⟨l.trans r.symm, ?_⟩
    intro j p q
    have eq : (l.trans r.symm).trans r = l := by ext u; simp
    rw [← transport _ _ _ r, eq]
    exact congrFun (agree j p) q

/-- The matching relation is covered exactly by the tagged subgroup colorings. -/
theorem certificate_iff (covers : Covers D G) (x : X) (y : Y) :
    Matching D x y ↔ ∃ c : Tagged (fun k => table D (G k)),
      LeftAccept (table D (G c.1)) x c.2.val ∧ RightAccept (table D (G c.1)) y c.2.val :=
  (matching_iff D G covers x y).trans (tagged_iff (fun k => table D (G k)) x y)

/-- Finiteness of the group gives finiteness of the set of candidate positions. -/
@[instance_reducible] def slotType (L : Boundary h) (j : Level h) : Fintype (Slot L j) := by
  letI : Fintype L.carrier := Fintype.ofFinite _
  exact Fintype.ofInjective (fun U : Slot L j => (U.val : Set L.carrier))
    (fun _ _ hU => Subtype.ext (SetLike.coe_injective hU))

/-- The number of subgroups of a specified order. -/
abbrev count (L : Boundary h) (j : Level h) : ℕ := @Fintype.card _ (slotType L j)

variable [Fintype K]

/-- Sum over the supplied representatives of the products over proper interior orders. -/
abbrev bound : ℕ := ∑ k, ∏ j : Level h, (1 + count (G k) j) ^ count (G k) j

variable [∀ j, Fintype (P j)]

local instance rowFintype (L : Boundary h) (j : Level h) :
    Fintype ((table D L).Row j) :=
  Fintype.ofSurjective (Set.rangeFactorization (D.required j)) Set.rangeFactorization_surjective

/-- Express the tagged bound without any choice of enumeration on its left. -/
theorem code_size {A B I : Type} (T : K → Table A B I) [Fintype I]
    [∀ k i, Fintype ((T k).Row i)] [∀ k i, Fintype ((T k).Slot i)] :
    Nat.card (Tagged T) ≤
      ∑ k, ∏ i, (1 + Fintype.card ((T k).Slot i)) ^ Fintype.card ((T k).Slot i) := by
  rw [Nat.card_eq_fintype_card]
  exact tagged_bound T

/-- Count all tagged codes, including those with empty acceptance rectangles. -/
theorem certificate_bound :
    Nat.card (Tagged (fun k => table D (G k))) ≤ bound G :=
  @code_size K _ X Y (Level h) (fun k => table D (G k)) _
    (fun k j => rowFintype D (G k) j) (fun k j => slotType (G k) j)

variable [Fintype X] [Fintype Y] {R : Type*}
  (D₀ : Transfer.Scores X Y R)
  (covers : Covers D G)
  (edges : ∀ x y, D₀.edge x y ↔ Matching D x y)

include covers edges

/-- For jointly attained scores on matching traces, the subgroup bound suffices
to attain half the least width, the best possible worst signed margin. -/
theorem optimal_prices :
    ∃ (g : ℝ) (S : Finset ℝ) (hS : S.Nonempty),
      S.card ≤ bound G ∧
      IsLeast (Set.range (fun r => D₀.right r - D₀.left r)) g ∧
      IsLeast (Set.range (fun r => bestMargin S hS (D₀.left r) (D₀.right r))) (g / 2) ∧
      ∀ (T : Finset ℝ) (hT : T.Nonempty), ∃ r, bestMargin T hT (D₀.left r) (D₀.right r) ≤ g / 2 :=
  @Transfer.optimal_prices X Y (Level h) K R (fun k => table D (G k)) _ _ _ _
    (fun k j => rowFintype D (G k) j) (fun k j => slotType (G k) j) D₀
    (fun x y => (edges x y).trans (matching_iff D G covers x y))

/-- In the forced case the same subgroup bound suffices for a strict price list. -/
theorem finite_prices (forced : ∀ r, D₀.left r < D₀.right r) :
    ∃ S : Finset ℝ, S.card ≤ bound G ∧ ∀ r, ∃ t ∈ S, D₀.left r < t ∧ t < D₀.right r :=
  @Transfer.finite_prices X Y (Level h) K R (fun k => table D (G k)) _ _ _ _
    (fun k j => rowFintype D (G k) j) (fun k j => slotType (G k) j) D₀
    (fun x y => (edges x y).trans (matching_iff D G covers x y)) forced

end

end LatticeStagePrices.Subgroups
