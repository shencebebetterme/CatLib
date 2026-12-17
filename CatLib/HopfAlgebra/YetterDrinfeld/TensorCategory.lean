/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:50:28 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Monoidal
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.CategoryTheory.Abelian.MatrixCoefficientCoend
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-! # The tensor category of Yetter–Drinfeld modules (EGNO 7.15.3)

The center inherits finite length through its faithful exact forgetful functor.
The equivalence then supplies duals and abelianness for Yetter–Drinfeld modules.
The Hopf algebra itself may be infinite dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

/-- The center of any tensor category is a tensor category. In particular,
there is no need to assume that the category has a projective generator. -/
@[instance_reducible] def TensorCategory.center (k : Type*) [Field k] (C : Type*)
    [Category* C] [TensorCategory k C] : TensorCategory k (Center C) := by
  let := FusionCenter.centerRigid (C := C)
  let := LocallyFinite.of_faithful_exact k (Center.forget C)
  let : IsMultitensorCategory k (Center C) := {}
  let : IsTensorCategory k (Center C) := {
    unit_scalars := Center.scalarEnd k _ (IsTensorCategory.unit_scalars (k := k) (C := C)) }
  exact TensorCategory.ofExisting k _

namespace YetterDrinfeldModule

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] (h : HasBijectiveAntipode k K)
local notation "Comod" => FiniteRightComodule k (Coopposite K)
local notation "Y" => YetterDrinfeldModule k K

/-- The forgetful functor identifies the unit with the trivial comodule. -/
theorem unit_scalars :
    letI := monoidalCategory k K h
    Function.Bijective (algebraMap k (End (𝟙_ Y))) := by
  let := monoidalCategory k K h
  have bij : Function.Bijective (algebraMap k (End (𝟙_ Y).comodule)) :=
    (leftComoduleTensorCategory h).toIsTensorCategory.unit_scalars
  constructor
  · intro a b hab
    exact bij.injective (End.ext (congrArg (fun f : End (𝟙_ Y) => f.asHom.f) hab))
  · intro f
    obtain ⟨a, ha⟩ := bij.surjective (End.of f.asHom.f)
    exact ⟨a, End.ext (hom_ext (congrArg End.asHom ha))⟩

/-- The tensor category in EGNO 7.15.3 with the corrected action and coaction.
The monoidal structure is definitionally the one in `monoidalCategory`. -/
@[instance_reducible] def tensorCategory : TensorCategory k Y := by
  letI : TensorCategory k Comod := leftComoduleTensorCategory h
  letI : TensorCategory k (Center Comod) := TensorCategory.center k Comod
  letI : RigidCategory (Center Comod) := (TensorCategory.center k Comod).rigid
  let := monoidalCategory k K h
  let e := (equivalence k K h).symm
  let : e.functor.Additive := inferInstanceAs (toCenter k K h).Additive
  let : e.functor.Linear k := inferInstanceAs ((toCenter k K h).Linear k)
  let : e.functor.Monoidal := toCenterMonoidal k K h
  let : HasFiniteProducts Y := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩
  let := abelianOfEquivalence e.functor
  letI : RigidCategory Y := rigidCategoryOfEquivalence e.toAdjunction
  let := monoidalPreadditive k K h
  let := monoidalLinear k K h
  let := LocallyFinite.of_faithful_exact k e.functor
  let : IsMultitensorCategory k Y := {}
  let : IsTensorCategory k Y := { unit_scalars := unit_scalars k K h }
  exact TensorCategory.ofExisting k _

end YetterDrinfeldModule
end CatLib
