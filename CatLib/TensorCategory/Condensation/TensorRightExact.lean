module

public import CatLib.TensorCategory.Condensation.TensorQuotient
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits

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

/-- The balanced quotient of a right exact family is right exact in its first argument. -/
theorem preservesCoequalizers_tensorRight
    [PreservesColimitsOfShape WalkingParallelPair (F ⋙ (rightModuleMonad R).forget)] :
    PreservesColimitsOfShape WalkingParallelPair ((F ⋙ tensorRight N) ⋙ (rightModuleMonad R).forget) := by
  let U := (rightModuleMonad R).forget
  let d := balancingDiagram F N
  let : PreservesColimitsOfShape WalkingParallelPair d :=
    preservesColimitsOfShape_of_evaluation _ _ fun j => by
      cases j with
      | zero => exact inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair
          ((F ⋙ U) ⋙ tensorRight R ⋙ tensorRight N.A))
      | one => exact inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair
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

end CatLib.RightModules
