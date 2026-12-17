/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:23:22 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.RegularTranslations

/-!
# Semilinear induction and the action on the recovered category

The right action on `I X` is the tensorator `I X ⊗ I 𝟙 ⟶ I(X ⊗ 𝟙)`
followed by `I(ρ_X)`. Consequently the shift `I X ≅ I(T g X)` intertwines
multiplication by `f` with multiplication by `R_g(f)`. Twisting the source
by `R_(g⁻¹)` makes this an isomorphism of right modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory CategoricalGroupAction Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] forgetAction

variable {G : Type*} [Group G] [Finite G] (C : Type*) [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C] [RigidCategory C]

local notation "I" => induction G C
local notation "A" => regularAlgebra G C
local notation "J" => CategoryTheory.Equivalence.functor (recovery G C)
local notation "a" => coinductionAdjunction G C
local notation "H" => TensorFunctor.unitInternalHom (a)
local notation "R" => regularRightTranslation G C

variable (G) in
/-- The module multiplication on `I X` uses the adjoint tensorator and the right unitor. -/
theorem recovery_action (X : C) :
    ((J).obj X).a = inductionTensorator G C X (𝟙_ C) ≫ (I).map (ρ_ X).hom := by
  apply coinduction_ext C
  rw [show ((recovery G C).functor.obj X).a = _ from
    ModuleInternalHom.comparison_action (H) X,
    inducedAction_counit, comp_hom, Category.assoc, induction_map_counit,
    ← Category.assoc, inductionTensorator_counit]

/-- The shift respects multiplication on `I X` up to translation of its scalar in `A`. -/
@[reassoc] theorem inductionShift_action (g : G) (X : C) :
    ((J).obj X).a ≫ inductionShift C g X =
      (inductionShift C g X ⊗ₘ regularTranslate C g) ≫ ((J).obj ((act C g).obj X)).a := by
  let := (a).rightAdjointLaxMonoidal
  rw [recovery_action, recovery_action, Category.assoc, inductionShift_naturality,
    inductionShift_tensor_assoc, ← Functor.map_comp,
    Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc, Functor.map_comp,
    regularTranslate_eq]
  erw [← μ_natural_right_assoc (I) ((act C g).obj X),
    ← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- After restriction of scalars along `R_(g⁻¹)`, the shift becomes linear over `A`. -/
def recoveryShift (g : G) (X : C) :
    (GaloisAlgebra.twist (A) (R) g).obj ((J).obj X) ≅ (J).obj ((act C g).obj X) :=
  Monad.Algebra.isoMk (asIso (inductionShift C g X)) (by
    change inductionShift C g X ▷ (A).X ≫ ((J).obj ((act C g).obj X)).a =
      (((I).obj X) ◁ GaloisAlgebra.actHom (A) (R) g⁻¹ ≫ ((J).obj X).a) ≫ inductionShift C g X
    rw [Category.assoc, inductionShift_action]
    change _ = _ ≫ (inductionShift C g X ⊗ₘ GaloisAlgebra.actHom (A) (R) g) ≫ _
    rw [← Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      GaloisAlgebra.actHom_comp, mul_inv_cancel, GaloisAlgebra.actHom_one, Category.id_comp,
      tensorHom_id])

/-- The comparison `S_g J ≅ J T_g` is natural in the object of `C`. -/
def recoveryActionIso (g : G) :
    letI := regularModuleAction G C
    (J) ⋙ act (RightModules (A).X) g ≅ act C g ⋙ (J) := by
  letI := regularModuleAction G C
  refine NatIso.ofComponents (fun X => recoveryShift C g X) ?_
  intro X Y f
  apply Monad.Algebra.Hom.ext
  change ((J).map f).f ≫ inductionShift C g Y = inductionShift C g X ≫ ((J).map ((act C g).map f)).f
  rw [recovery_map, recovery_map, inductionShift_naturality]

end CatLib.EquivariantObject
