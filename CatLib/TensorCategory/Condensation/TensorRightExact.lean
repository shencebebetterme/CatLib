/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:59:09 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Monad.Limits

/-! # Right exactness of tensoring over a braided commutative algebra -/

@[expose] public section
noncomputable section

namespace CatLib.RightModules
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  {R : C} [MonObj R] [IsCommMonObj R] (F : D ⥤ RightModules R) (N : RightModules R)

private def balancingDiagram : D ⥤ WalkingParallelPair ⥤ C where
  obj X := parallelPair ((F.obj X).a ▷ N.A)
    ((α_ (F.obj X).A R N.A).hom ≫ (F.obj X).A ◁ N.action.braidedLeftAction)
  map {X Y} f := parallelPairHom _ _ _ _ ((F.map f).f ▷ R ▷ N.A) ((F.map f).f ▷ N.A)
    (by rw [← comp_whiskerRight, ← (F.map f).h, comp_whiskerRight]; rfl)
    (by slice_lhs 2 3 => rw [whisker_exchange]
        simp)
  map_id X := by ext j; cases j <;> simp; rfl
  map_comp f g := by ext j; cases j <;> simp

/-- Balanced tensoring preserves colimits of a given shape whenever
the underlying family and the ambient tensor products preserve them. -/
theorem preservesColimitsOfShape_tensorRight (J : Type*) [Category* J]
    [∀ X : C, PreservesColimitsOfShape J (tensorRight X)]
    [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J (F ⋙ (rightModuleMonad R).forget)] :
    PreservesColimitsOfShape J ((F ⋙ tensorRight N) ⋙ (rightModuleMonad R).forget) := by
  let U := (rightModuleMonad R).forget
  let d := balancingDiagram F N
  let : PreservesColimitsOfShape J d :=
    preservesColimitsOfShape_of_evaluation _ _ fun j => by
      cases j with
      | zero => exact inferInstanceAs (PreservesColimitsOfShape J
          ((F ⋙ U) ⋙ tensorRight R ⋙ tensorRight N.A))
      | one => exact inferInstanceAs (PreservesColimitsOfShape J
          ((F ⋙ U) ⋙ tensorRight N.A))
  let e : d ⋙ colim ≅ (F ⋙ tensorRight N) ⋙ U := NatIso.ofComponents
    (fun _ => Iso.refl _) (fun f => by
      dsimp
      rw [Category.id_comp, Category.comp_id]
      apply coequalizer.hom_ext
      change colimit.ι _ WalkingParallelPair.one ≫ colimMap _ = _
      rw [ι_colimMap]
      symm
      have h := (Functor.LaxMonoidal.μ_natural_left U (F.map f) N).symm
      dsimp only [U] at h
      rw [forget_tensorator, forget_tensorator] at h
      exact h)
  exact preservesColimitsOfShape_of_natIso e
/-- The balanced quotient of a right exact family is right exact in its first argument. -/
theorem preservesCoequalizers_tensorRight
    [PreservesColimitsOfShape WalkingParallelPair (F ⋙ (rightModuleMonad R).forget)] :
    PreservesColimitsOfShape WalkingParallelPair ((F ⋙ tensorRight N) ⋙ (rightModuleMonad R).forget) := by
  exact preservesColimitsOfShape_tensorRight F N WalkingParallelPair

/-- Balanced tensor product by a module preserves coequalizers even when
the algebra is not separable. -/
theorem tensorRight_preservesCoequalizers {Z : C} [MonObj Z] [IsCommMonObj Z]
    (N : RightModules Z) : PreservesColimitsOfShape WalkingParallelPair (tensorRight N) := by
  let : PreservesColimitsOfShape WalkingParallelPair ((rightModuleMonad Z) : C ⥤ C) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (tensorRight Z))
  let : PreservesColimitsOfShape WalkingParallelPair (tensorRight N ⋙ (rightModuleMonad Z).forget) :=
    preservesCoequalizers_tensorRight (𝟭 (RightModules Z)) N
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (rightModuleMonad Z).forget

end CatLib.RightModules
