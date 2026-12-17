/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:29:21 +08:00
-/
module

import Mathlib.CategoryTheory.Adjunction.Unique
public import CatLib.FusionCategory.Frobenius.LocalIndex
public import CatLib.TwoCategory.ChangeAlgebra
public import CatLib.TwoCategory.Modules.Adjoints
public import CatLib.TensorCategory.Module.Reconstruction
public import CatLib.TensorCategory.Module.RegularModuleHom

/-! # The induced module functor on the projected internal end

Construct the functor of Proposition 10.3 by its right adjoint, the
internal Hom out of J with scalars restricted to the projected algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped Classical MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

universe u w
variable {C : Type u} [Category.{0} C] [FusionCategory ℂ C]
    {M : Type w} [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]

/-- The internal end of the regular right module is the algebra itself. -/
def regularEndWitness (B : C) [MonObj B] :
    ModuleInternalHom C (RightModules.regular B) (RightModules.regular B) B where
  homEquiv := ((rightModuleMonad B).adj.homEquiv _ (RightModules.regular B)).symm
  homEquiv_comp f g := by
    refine ((rightModuleMonad B).adj.homEquiv_naturality_left_symm (Y := RightModules.regular B) f g).trans ?_
    have h : (rightModuleMonad B).free.map f = f ⊵ₗ RightModules.regular B := by
      apply Monad.Algebra.Hom.ext
      change f ▷ B = f ⊗ₘ 𝟙 B
      simp
    rw [h]
    rfl

/-- Induction along an algebra mapping to the internal end. On all
free objects the result is the action on J, naturally in the acting object. -/
theorem induction_on_free {J : M} {H : M → C}
    (a : ∀ Y, ModuleInternalHom C J Y (H Y)) (ss : ∀ Y : M, IsFiniteSemisimple Y)
    {B : C} [MonObj B] (i : B ⟶ (endAlgebra (a J)).X) [IsMonHom i] :
    ∃ F : RightExactModuleFunctor C (RightModules B) M ℂ,
      Nonempty ((rightModuleMonad B).free ⋙ F.obj.toFunctor ≅ actionRight C J) := by
  let G := (comparisonModuleFunctor a).comp (RightModules.restrictScalarsModuleFunctor i)
  let : (actionRight C J).Additive := Functor.additive_of_preserves_binary_products _
  let lin := ModuleAdjunction.rightAdjoint_kLinear ℂ (actionAdjunction a)
  let add : (functor a).Additive := Functor.additive_of_preserves_binary_products (functor a)
  let : G.toFunctor.Additive := {
    map_add := by
      intro X Y f g
      apply Monad.Algebra.Hom.ext
      exact (functor a).map_add }
  let : G.toFunctor.Linear ℂ := {
    map_smul := by
      intro X Y f r
      apply Monad.Algebra.Hom.ext
      exact (functor a).map_smul r f }
  let (X : M) := projective_of_semisimple ss X
  let T : RightExactModuleFunctor C M (RightModules B) ℂ :=
    ⟨G,(exact_of_all_projective G.toFunctor).2,inferInstance⟩
  have ex : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple ss _
  let d := RightExactModuleFunctor.leftAdjointData T ex
  let adj : (rightModuleMonad B).free ⋙ d.1.obj.toFunctor ⊣ functor a :=
    (rightModuleMonad B).adj.comp d.2.adj
  exact ⟨d.1,⟨adj.leftAdjointUniq (actionAdjunction a)⟩⟩

/-- The projected algebra, its simple generator, indecomposability
and the induced C-module functor are constructed from the action. -/
theorem induced_generator [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)
    {J : M} [Simple J] {H : M → C} (a : ∀ Y, ModuleInternalHom C J Y (H Y))
    (ss : ∀ Y : M, IsFiniteSemisimple Y) :
    ∃ (B : C) (_ : MonObj B), Nonempty (B ≅ (E.supportedPart (H J)).obj) ∧
      IsSeparableAlgebraObject B ∧ Simple (RightModules.regular B) ∧
      IsIndecomposableSemisimpleAction (C := C) (M := RightModules B) ∧
      ∃ F : RightExactModuleFunctor C (RightModules B) M ℂ,
        Nonempty (F.obj.toFunctor.obj (RightModules.regular B) ≅ J) := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let b := fun Y => restrictedHom E (a Y)
  let D := endAlgebra (b J)
  let B := E.property.ι.mapMon.obj D
  let i : B.X ⟶ (endAlgebra (a J)).X := (E.supportedPart (H J)).ι
  let : IsMonHom i := projected_isMonHom E (a J)
  have sep : IsSeparableAlgebraObject B.X := (separable_endAlgebra ℂ b ss).map E.property.ι D.X
  have dim : Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 :=
    (tensorUnitHomEquiv (k := ℂ) E.property.ι E.property.fullyFaithfulι D.X).finrank_eq.symm.trans
      (internalEnd_connected (b J))
  let sem := RightModules.semisimple_of_fusion ℂ sep
  let s := RightModules.simple_regular_of_finrank_one ℂ B.X (sem _) dim
  have irr := RightModules.indecomposable_of_simple_regular B.X sem s
  obtain ⟨F,⟨r⟩⟩ := induction_on_free a ss i
  exact ⟨B.X,inferInstance,⟨Iso.refl _⟩,sep,s,irr,F,
    ⟨F.obj.toFunctor.mapIso (RightModules.freeUnitIsoRegular B.X).symm ≪≫
      r.app (𝟙_ C) ≪≫ λₗ[C] J⟩⟩

end CatLib.Frobenius.Local
