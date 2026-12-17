/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 16:23:52 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.ExtensionLax
public import CatLib.FusionCategory.ModularHeight.ExtensionOplax
public import CatLib.CategoryTheory.Abelian.FiniteLeftAdjoint
public import CatLib.TensorCategory.Condensation.ReverseTensor
public import CatLib.TensorCategory.Module.DualRigidity
public import CatLib.TensorCategory.Module.TensorFunctorReconstruction
public import Mathlib.Analysis.Complex.Basic

/-! # Strong monoidal extension of scalars between condensations

A morphism of connected étale algebras induces a linear tensor functor
on categories of right modules. The composite with restriction of scalars
is tensoring on the right by the restricted regular module. -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace TensorFunctor
variable {C D : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  [Category* D] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

/-- The projection formula for a tensor functor with rigid source. -/
def projectionIso (X : C) (Y : D) : R.obj (F.obj X ⊗ Y) ≅ X ⊗ R.obj Y := by
  letI := leftAction F
  exact (ModuleInternalHom.lineator (unitInternalHom a) X Y).symm

def inducedTensorIso (X : C) : R.obj (F.obj X) ≅ X ⊗ R.obj (𝟙_ D) :=
  R.mapIso (ρ_ _).symm ≪≫ projectionIso a X _

end TensorFunctor

namespace RightModules

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {A B : C} [MonObj A] [MonObj B] [IsCommMonObj A] [IsCommMonObj B]
  (i : B ⟶ A) [IsMonHom i]

private theorem monoidal_free_adj (D : C) [MonObj D] [IsCommMonObj D] :
    (rightModuleMonad D).adj.IsMonoidal := by
  let := (rightModuleMonad D).adj.leftAdjointOplaxMonoidal
  exact inferInstanceAs (rightModuleMonad D).adj.IsMonoidal

/-- Extension of scalars is strong monoidal whenever the smaller algebra is
separable and restriction admits a left adjoint. -/
theorem extension_monoidal {L : RightModules B ⥤ RightModules A}
    (b : L ⊣ restrictScalars i) (sep : IsSeparableAlgebraObject B) : Nonempty L.Monoidal := by
  let a := (rightModuleMonad B).adj
  let d : (rightModuleMonad A).free ⊣ restrictScalars i ⋙ (rightModuleMonad B).forget :=
    (rightModuleMonad A).adj
  have : a.IsMonoidal := monoidal_free_adj B
  have : d.IsMonoidal := by
    constructor
    · exact (restrict_comp_unit i).trans (monoidal_free_adj A).leftAdjoint_ε
    · intro X Y
      exact (restrict_comp_tensor i X Y).trans ((monoidal_free_adj A).leftAdjoint_μ X Y)
  exact monoidalOfAdjointComposite a b d (fun X => ⟨X.A, nonempty_freeRetract sep X⟩)

end

variable {k C : Type*} [Field k] [Category* C] [FusionCategory k C] [BraidedCategory C]
    {A B : C} [MonObj A] [MonObj B]

/-- The induction functor on right modules for the positive crossing. -/
theorem exists_positive_extension (i : B ⟶ A) [IsMonHom i]
    (hB : IsConnectedEtaleAlgebraObject k B) (hA : IsConnectedEtaleAlgebraObject k A) :
    letI := fusion k B hB
    letI := fusion k A hA
    ∃ F : RightModules B ⥤ RightModules A,
      F.Additive ∧ F.Linear k ∧ Nonempty F.Monoidal ∧ Nonempty (F ⊣ restrictScalars i) ∧
      ∀ X, Nonempty ((restrictScalars i).obj (F.obj X) ≅
        X ⊗ (restrictScalars i).obj (𝟙_ (RightModules A))) := by
  let := fusion k B hB
  let := fusion k A hA
  let := hA.1.1
  let := hB.1.1
  let := rigid k B hB.1.2
  let R := restrictScalars i
  let : R.Additive := ⟨by intros; rfl⟩
  let : R.Linear k := ⟨by intros; rfl⟩
  let (M : RightModules A) : Projective M :=
    projective_of_semisimple (semisimple_of_fusion k hA.1.2) M
  let := (exact_of_all_projective R).1
  let : R.IsRightAdjoint := FiniteLeftAdjoint.isRightAdjoint k R
  let L := R.leftAdjoint
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts L
  let : L.Additive := Functor.additive_of_preservesBinaryBiproducts _
  let b := Adjunction.ofIsRightAdjoint R
  let : L.Monoidal := (extension_monoidal i b hB.1.2).some
  exact ⟨L, inferInstance, ModuleAdjunction.leftAdjoint_kLinear k b, ⟨inferInstance⟩,
    ⟨b⟩, fun X => ⟨TensorFunctor.inducedTensorIso b X⟩⟩

end RightModules

namespace ModularHeight
open RightModules
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B]

/-- Monoidal induction with the negative crossing used in central induction. -/
theorem exists_extension (i : B ⟶ A) [IsMonHom i]
    (hB : IsConnectedEtaleAlgebraObject ℂ B) (hA : IsConnectedEtaleAlgebraObject ℂ A) :
    letI := negativeFusion ℂ B hB
    letI := negativeFusion ℂ A hA
    ∃ F : RightModules B ⥤ RightModules A,
      F.Additive ∧ F.Linear ℂ ∧ Nonempty F.Monoidal ∧ Nonempty (F ⊣ restrictScalars i) ∧
      ∀ X, Nonempty ((restrictScalars i).obj (F.obj X) ≅
        X ⊗ (restrictScalars i).obj (𝟙_ (RightModules A))) := by
  let := hA.1.1
  let := hB.1.1
  let ca := commutative_reverse A
  let cb := commutative_reverse B
  let := reverseBraiding C
  exact exists_positive_extension i ⟨⟨cb, hB.1.2⟩, hB.2⟩ ⟨⟨ca, hA.1.2⟩, hA.2⟩

end ModularHeight
end CatLib
