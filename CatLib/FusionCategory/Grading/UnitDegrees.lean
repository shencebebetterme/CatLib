/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:20:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.UniversalCharacter
public import CatLib.FusionCategory.Center.IdentityScalars

/-! # Degrees of invertible objects

Every fusion grading induces a homomorphism on invertible classes.
For a universal grading its character pairing is the restriction of
tensor automorphisms of the identity to the invertible objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory TensorIdentityAut
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
  (γ : FusionGrading k C G) {X Y : C}

/-- The degree of an invertible object, without a separate simplicity hypothesis. -/
def degreeOfInvertible (hx : IsTensorInvertible X) : G :=
  letI := FusionCategory.simpleUnit (C := C) k
  letI := hx.simple
  γ.degree (SimpleClass.of X)

theorem component_invertible (hx : IsTensorInvertible X) :
    γ.component k C (γ.degreeOfInvertible hx) X := by
  let := FusionCategory.simpleUnit (C := C) k
  let := hx.simple
  exact (γ.component k C _).prop_of_iso (SimpleClass.repOfIso X)
    ((γ.component_simple_rep _ _).mpr rfl)

theorem degreeOfInvertible_congr (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y)
    (i : X ≅ Y) : γ.degreeOfInvertible hx = γ.degreeOfInvertible hy := by
  let := FusionCategory.simpleUnit (C := C) k
  let := hx.simple
  let := hy.simple
  exact congrArg γ.degree (SimpleClass.of_eq_iff.mpr ⟨i⟩)

theorem degreeOfInvertible_tensor (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    γ.degreeOfInvertible (hx.tensor hy) = γ.degreeOfInvertible hx * γ.degreeOfInvertible hy := by
  let := FusionCategory.simpleUnit (C := C) k
  let := (hx.tensor hy).simple
  have a := γ.tensor_support (γ.component_invertible hx) (γ.component_invertible hy)
  exact (γ.component_simple_rep _ (SimpleClass.of (X ⊗ Y))).mp
    ((γ.component k C _).prop_of_iso (SimpleClass.repOfIso _).symm a)

/-- The degree map on the group of invertible classes. -/
def unitDegree : (Skeleton C)ˣ →* G :=
  IsTensorInvertible.descend (fun {_} => γ.degreeOfInvertible)
    (fun {_ _} => γ.degreeOfInvertible_congr) (fun {_ _} => γ.degreeOfInvertible_tensor)

@[simp] theorem unitDegree_classOf (hx : IsTensorInvertible X) :
    γ.unitDegree hx.classOf = γ.degreeOfInvertible hx :=
  IsTensorInvertible.descend_apply (fun {_} => γ.degreeOfInvertible)
    (fun {_ _} => γ.degreeOfInvertible_congr) (fun {_ _} => γ.degreeOfInvertible_tensor) hx

variable {γ}

theorem IsUniversal.restrictUnits_apply (h : γ.IsUniversal) (s : TensorIdentityAut C)
    (u : (Skeleton C)ˣ) :
    restrictUnits k s u = h.characterEquiv s (γ.unitDegree u) := by
  obtain ⟨X,hx,rfl⟩ := IsTensorInvertible.exists_rep u
  rw [unitDegree_classOf]
  apply Units.ext
  apply (hx.hasScalarEnd (hasScalarEnd_unit k)).smul_id_injective
  exact (s.restrictUnits_spec k hx).symm.trans
    (h.characterEquiv_spec s (γ.component_invertible hx))

end CatLib.FusionGrading
