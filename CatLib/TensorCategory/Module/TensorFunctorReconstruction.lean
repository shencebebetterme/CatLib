/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 07:14:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.Reconstruction
public import Mathlib.CategoryTheory.Monoidal.Action.End

/-! # Reconstruction for tensor functors with a right adjoint

For a tensor functor `F : C → D` with right adjoint `R`, let `C` act on
`D` by `X ⊙ V = F(X) ⊗ V`. Then `[𝟙,V] = R(V)` and composition makes
`R(𝟙)` an algebra. If the counit is epic and `D` is semisimple, the
comparison identifies `D` with right modules over this algebra in `C`.
See EGNO, *Tensor Categories*, §§7.10 and 8.12.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
namespace TensorFunctor
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)

/-- Restrict the left regular action along `F`, so `X ⊙ V = F(X) ⊗ V`. -/
@[instance_reducible] def leftAction (F : C ⥤ D) [F.Monoidal] : MonoidalLeftAction C D :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop D D)

/-- Under the restricted action, `R(V)` represents `[𝟙,V]` by adjunction
and the right unitor `F(X) ⊗ 𝟙 ≅ F(X)`. -/
def unitInternalHom (V : D) : letI := leftAction F; ModuleInternalHom C (𝟙_ D) V (R.obj V) := by
  letI := leftAction F
  exact {
    homEquiv {X} := (a.homEquiv X V).symm.trans ((ρ_ (F.obj X)).symm.homCongr (Iso.refl V))
    homEquiv_comp {X Y} f g := by
      change (ρ_ (F.obj X)).hom ≫ (F.map (f ≫ g) ≫ a.counit.app V) ≫ 𝟙 _ =
        F.map f ▷ (𝟙_ D) ≫ (ρ_ (F.obj Y)).hom ≫ (F.map g ≫ a.counit.app V) ≫ 𝟙 _
      simp [Functor.map_comp] }

theorem unitInternalHom_eval (V : D) : letI := leftAction F;
    (unitInternalHom a V).eval = (ρ_ (F.obj (R.obj V))).hom ≫ a.counit.app V := by
  change (ρ_ _).hom ≫ (F.map (𝟙 _) ≫ a.counit.app V) ≫ 𝟙 _ = _
  simp

/-- The induced unit algebra `R(𝟙_D) = [𝟙_D,𝟙_D]` has multiplication
given by composition of internal endomorphisms. -/
def inducedUnitAlgebra : Mon C := by
  letI := leftAction F
  exact ModuleInternalHom.endAlgebra (unitInternalHom a (𝟙_ D))

end TensorFunctor

namespace TensorFunctor
universe v u w
variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R) [Abelian C] [Abelian D] [RightRigidCategory C]

/-- The comparison `V ↦ R(V)` with its right `R(𝟙)`-action is a module
equivalence if the counit is epic and every object of `D` is finite semisimple. -/
def inducedUnitModules [∀ V, Epi (a.counit.app V)] (ss : ∀ V : D, IsFiniteSemisimple V) :
    letI := leftAction F
    ModuleEquivalence C D (RightModules (inducedUnitAlgebra a).X) := by
  letI := leftAction F
  let h := unitInternalHom a
  let (V : D) : Epi (h V).eval := by rw [unitInternalHom_eval]; infer_instance
  let : (ModuleInternalHom.functor h).Faithful := ModuleInternalHom.faithful_of_epi_eval h
  let (V : D) : Projective V := projective_of_semisimple ss V
  let := (exact_of_all_projective (ModuleInternalHom.functor h)).2
  exact {
    toModuleFunctor := ModuleInternalHom.comparisonModuleFunctor h
    isEquivalence := (ModuleInternalHom.reconstructionOfFaithful h).isEquivalence_functor }

end TensorFunctor
end CatLib
