/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:49:31 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Tensor
public import CatLib.CategoryTheory.Abelian.PresentationIso

/-! # Strong monoidality of the central algebra comparison -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
universe v
variable {C D : Type*} [Category.{v} C] [Category.{v} D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction
open scoped MonoidalLeftAction
local notation "A" => Mon.X (inducedUnitAlgebra a)
local notation "e" => a.counit.app (𝟙_ D)
variable [RigidCategory C]
local notation "H" => unitInternalHom a
open scoped CentralMonObj
local notation "K" => modules a
open Limits
theorem freeIso_unit (X : C) :
    (rightModuleMonad (A)).η.app X ≫ (freeIso a X).hom.f = a.unit.app X := by
  rw [freeIso_hom]
  apply (a.homEquiv _ _).symm.injective
  change F.map (((ρ_ X).inv ≫ X ◁ MonObj.one (X := A)) ≫ (project a X).hom) ≫ a.counit.app _ =
    F.map (a.unit.app X) ≫ a.counit.app _
  rw [F.map_comp,F.map_comp,assoc,assoc,project_counit]
  erw [← δ_natural_right_assoc,
    ← whiskerLeft_comp_assoc,one_counit]
  erw [a.left_triangle_components]
  simp

theorem productMap_unit (X : C) (Y : D) :
    a.unit.app X ▷ R.obj Y ≫ productMap a (F.obj X) Y = (leftFormula a X Y).hom := by
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,F.map_comp,assoc,
    productMap_counit,leftFormula_counit]
  erw [← δ_natural_left_assoc,MonoidalCategory.tensorHom_def,
    ← comp_whiskerRight_assoc,a.left_triangle_components,id_whiskerRight,id_comp]
  rfl

variable [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "U" => Monad.forget (rightModuleMonad (A))

theorem tensorator_free (X : C) (Y : D) : IsIso (tensorator a (F.obj X) Y) := by
  suffices hi : IsIso ((U).map (tensorator a (F.obj X) Y)) from isIso_of_reflects_iso _ (U)
  let g := freeIso a X
  let T := (K).obj Y
  let j := (U).mapIso (CentralMonObj.freeTensorIso (A) X T ≪≫ whiskerRightIso g T)
  have fac : j.hom ≫ (U).map (tensorator a (F.obj X) Y) = (leftFormula a X Y).hom := by
    change ((CentralMonObj.freeTensorIso (A) X T).hom.f ≫ (U).map (g.hom ▷ T)) ≫ _ = _
    rw [CentralMonObj.freeTensorIso_hom]
    simp only [Category.assoc]
    have w := μ_natural_left_assoc (U) g.hom T (tensorator a (F.obj X) Y).f
    simp only [CentralMonObj.forget_tensorator] at w
    erw [← w, quotient_tensorator, ← comp_whiskerRight_assoc, freeIso_unit, productMap_unit]
  rw [← Iso.eq_inv_comp] at fac
  rw [fac]
  infer_instance

variable [Abelian C] [Abelian D] [RigidCategory D] [MonoidalPreadditive D]
    [R.Faithful] [PreservesFiniteColimits R]

@[instance_reducible] def strong : (K).Monoidal := by
  let := a.isRightAdjoint
  let := R.additive_of_preserves_binary_products
  letI := lax a
  let : IsIso (ε (K)) := (unitIso a).isIso_hom
  let (X Y : D) : IsIso (μ (K) X Y) := by
    let t : (K) ⋙ tensorRight ((K).obj Y) ⟶ tensorRight Y ⋙ (K) := {
      app W := μ (K) W Y
      naturality _ _ f := μ_natural_left (K) f Y }
    suffices hi : IsIso ((U).map (μ (K) X Y)) from isIso_of_reflects_iso _ (U)
    let := (tensorRightAdjunction (ᘁY) Y).isRightAdjoint
    refine isIso_of_generating_epis («H» := tensorRight Y ⋙ R) (Functor.whiskerRight t (U)) ?_ X
    intro W
    let p := a.counit.app W
    refine ⟨_,p,inferInstance,?_,?_⟩
    · change Epi ((U).map ((K).map p ▷ (K).obj Y))
      have h := μ_natural_left (U) ((K).map p) ((K).obj Y)
      refine @epi_of_epi_fac _ _ _ _ _ _ _ _ ?_ h.symm
      rw [CentralMonObj.forget_tensorator]
      have : Epi (R.map p ▷ R.obj Y) := inferInstanceAs (Epi ((tensorRight (R.obj Y)).map (R.map p)))
      exact epi_comp (R.map p ▷ R.obj Y) _
    · have := tensorator_free a (R.obj W) Y
      exact inferInstanceAs (IsIso ((U).map (tensorator a (F.obj (R.obj W)) Y)))
  exact Functor.Monoidal.ofLaxMonoidal _

end TensorFunctor
end CatLib
