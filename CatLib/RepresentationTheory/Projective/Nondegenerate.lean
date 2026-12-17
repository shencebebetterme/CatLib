/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:39:54 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Algebra
public import CatLib.HopfAlgebra.FiniteModuleRep.SimpleRing
public import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! # Nondegenerate cocycles and groups of central type

EGNO Definition 7.12.21 and the algebraic step of Corollary 7.12.24.
A nondegenerate multiplier turns its twisted group algebra into a simple
algebra. Over an algebraically closed field this is precisely the condition
for the projective representation category to be equivalent to vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- A finite group is of central type over `k` if it has a normalized
multiplier whose twisted group algebra is simple. The one-point action
groupoid writes this definition for any group, without choosing an embedding. -/
def IsCentralType (k : Type u) [Field k] (H : Type v) [Group H] [Finite H] : Prop :=
  ∃ (ψ : H → H → kˣ) (h : IsActionGroupoidCocycle (1 : H →* Equiv.Perm Unit) (fun _ => ψ)),
    IsSimpleRing (TwistedActionAlgebra.algebra _ _ h)

namespace ProjectiveRep

variable {L : Subgroup G} {ψ : L → L → kˣ}
    (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

/-- EGNO 7.12.21. The twisted group algebra of a nondegenerate cocycle is simple. -/
def Nondegenerate : Prop := IsSimpleRing (TwistedGroupAlgebra hψ h1)

variable [Finite L]

/-- The twisted group algebra has one basis element per group element. -/
theorem finrank_twistedGroupAlgebra :
    Module.finrank k (TwistedGroupAlgebra hψ h1) = Nat.card L := by
  let := Fintype.ofFinite L
  rw [Module.finrank_eq_card_basis (basis hψ h1), Nat.card_eq_fintype_card]

/-- An ordinary equivalence with vector spaces implies nondegeneracy,
without requiring any compatibility with the group action. -/
theorem nondegenerate_of_equivalence (e : ProjectiveRep ψ ≌ FGModuleCat.{u} k) :
    Nondegenerate hψ h1 := by
  let : FiniteDimensional k (TwistedGroupAlgebra hψ h1) := Module.Finite.of_basis (basis hψ h1)
  exact FiniteModuleRep.isSimpleRing_of_equivalence k _
    ((algebraEquivalence hψ h1).symm.trans e)

/-- The algebraic criterion used in the classification of twists in `k[G]`.
No restriction on the characteristic of the algebraically closed field is needed. -/
theorem nondegenerate_iff [IsAlgClosed k] :
    Nondegenerate hψ h1 ↔ ∃ E : ProjectiveRep ψ ≌ FGModuleCat.{u} k, E.functor.Linear k := by
  let : FiniteDimensional k (TwistedGroupAlgebra hψ h1) := Module.Finite.of_basis (basis hψ h1)
  constructor
  · intro h
    obtain ⟨e, he⟩ := (FiniteModuleRep.isSimpleRing_iff_linearEquivalence k _).mp h
    exact ⟨(algebraEquivalence hψ h1).trans e,
      inferInstanceAs ((toAlgebra hψ h1 ⋙ e.functor).Linear k)⟩
  · rintro ⟨e, _⟩
    exact nondegenerate_of_equivalence hψ h1 e

variable {hψ h1}

/-- A nondegenerate multiplier witnesses central type. -/
theorem Nondegenerate.isCentralType (h : Nondegenerate hψ h1) : IsCentralType k L :=
  ⟨ψ, onePointCocycle hψ h1, h⟩

end ProjectiveRep

/-- For a subgroup the intrinsic definition uses the same cocycles as the
restriction construction of EGNO 7.4.9. -/
theorem isCentralType_iff (k : Type u) [Field k] (L : Subgroup G) [Finite L] :
    IsCentralType k L ↔ ∃ (ψ : L → L → kˣ)
      (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1),
        ProjectiveRep.Nondegenerate hψ h1 := by
  constructor
  · rintro ⟨ψ, h, hs⟩
    exact ⟨ψ, fun a b c => by simpa using h.assoc () a b c, h.left_unit () 1, hs⟩
  · rintro ⟨ψ, hψ, h1, h⟩
    exact h.isCentralType

/-- The order of a group of central type is the square of the size of the
matrix algebra supplied by Wedderburn–Artin. -/
theorem IsCentralType.card_isSquare [IsAlgClosed k] [Finite G] (h : IsCentralType k G) :
    IsSquare (Nat.card G) := by
  let := Fintype.ofFinite G
  obtain ⟨ψ, hc, hs⟩ := h
  let A := TwistedActionAlgebra.algebra _ _ hc
  let b := TwistedActionAlgebra.basis _ _ hc
  let : FiniteDimensional k A := Module.Finite.of_basis b
  obtain ⟨n, _, ⟨i⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k A
  refine ⟨n, ?_⟩
  have hd : Module.finrank k A = Fintype.card (Unit × G) := Module.finrank_eq_card_basis b
  simpa [hd, Module.finrank_matrix,
    Nat.card_eq_fintype_card] using i.toLinearEquiv.finrank_eq

/-- In particular, every nondegenerate cocycle is on a group of square order. -/
theorem ProjectiveRep.Nondegenerate.card_isSquare [IsAlgClosed k] {L : Subgroup G} [Finite L]
    {ψ : L → L → kˣ} {hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ}
    {h1 : ψ 1 1 = 1} (h : ProjectiveRep.Nondegenerate hψ h1) :
    IsSquare (Nat.card L) := h.isCentralType.card_isSquare

end CatLib
