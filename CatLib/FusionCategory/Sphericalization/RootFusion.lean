/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:06:15 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.RootRigid
public import CatLib.FusionCategory.Sphericalization.RootSemisimple
public import CatLib.FusionCategory.Sphericalization.RootSimple
public import CatLib.FusionCategory.Equivalence

/-! # Fusion structure on the cyclic root cover -/

@[expose] public section
noncomputable section
namespace CatLib.RootCover
open CategoryTheory MonoidalCategory Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (N : ℕ) [NeZero N]

instance : MonoidalPreadditive (Cover C N) := monoidalPreadditive_of_faithful (forget C N)

/-- The root cover is fusion with the original category's tensor unit and
the duality of pivotal pairs. -/
instance isFusion : IsFusionCategory ℂ (Cover C N) := by
  let ss : ∀ X : Cover C N, IsFiniteSemisimple X := semisimple
  let : Finite (SimpleClass (Cover C N)) := Finite.of_equiv _ (simpleEquiv C N)
  let : LocallyFinite ℂ (Cover C N) := {
    hom_finite X Y := FiniteDimensional.of_injective
      ((forget C N).mapLinearMap ℂ) (forget C N).map_injective
    finite_length X := (ss X).hasFiniteLength }
  let : MonoidalLinear ℂ (Cover C N) := MonoidalLinear.ofFaithful ℂ (forget C N)
  let : IsMultitensorCategory ℂ (Cover C N) := {}
  apply IsFusionCategory.ofSemisimple ℂ _ ss
  let U := 𝟙_ (Cover C N)
  have scalar (r : ℂ) : ((algebraMap ℂ (End U) r).asHom).1 =
      (algebraMap ℂ (End (𝟙_ C)) r).asHom := rfl
  have hb := IsTensorCategory.unit_scalars (k := ℂ) (C := C)
  constructor
  · intro r s hrs
    apply hb.injective
    exact End.ext ((scalar r).symm.trans ((congrArg (fun z : End U => z.asHom.1) hrs).trans (scalar s)))
  · intro f
    obtain ⟨r, hr⟩ := hb.surjective (End.of f.asHom.1)
    exact ⟨r, End.ext (Subtype.ext ((scalar r).trans (congrArg End.asHom hr)))⟩

instance fusion : FusionCategory ℂ (Cover C N) := FusionCategory.ofExisting ℂ _

/-- The tautological pivotal dimension is the quantum trace of the chosen lift. -/
theorem pivotal_dimension (X : Cover C N) :
    pivotalDimension ℂ (pivotal C N) X = quantumDimension ℂ X.lift.hom := by
  let e := TensorCategory.unitEndEquiv (C := C) (k := ℂ)
  let E := TensorCategory.unitEndEquiv (C := Cover C N) (k := ℂ)
  have val (z : ℂ) : (E z).asHom.1 = (e z).asHom := rfl
  change E.symm ((pivotal C N).dim X) = e.symm (leftQuantumTrace X.lift.hom)
  apply e.injective
  rw [AlgEquiv.apply_symm_apply]
  apply End.ext
  rw [← val, AlgEquiv.apply_symm_apply]
  rfl

end CatLib.RootCover
