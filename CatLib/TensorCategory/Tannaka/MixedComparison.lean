/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:06:30 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ExtendedTensor
public import CatLib.TensorCategory.Tannaka.MixedScalars

/-! # Mixed characters compare functors after two scalar extensions

A character of the mixed algebra determines both embeddings of the
coefficient field. Its values on matrix coefficients are linear for
the target embedding and semilinear for the source embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed

open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
open Tannaka Tannaka.FieldExtension
set_option backward.isDefEq.respectTransparency false

universe u
variable {K Ω : Type u} [Field K] [Field Ω] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]
    [∀ X, FiniteDimensional K (G.obj X)] (χ : Mixed F G →+* Ω)

/-- Scalar extension on vectors. -/
abbrev leftField : K →+* Ω := χ.comp (source F G)

/-- Scalar extension on covectors. -/
abbrev rightField : K →+* Ω := χ.comp (algebraMap K (Mixed F G))

omit [F.Additive] [G.Additive] in
/-- Represent the mixed functional by a vector in the extended target. -/
theorem exists_image (X : C) (x : F.obj X) :
    ∃ y : (ModuleCat.extendScalars (rightField F G χ)).obj (G.obj X),
      ∀ φ, form (rightField F G χ) (G.obj X) φ y = χ (mixedCoeff F G X x φ) := by
  refine exists_vector _ _ _ (fun φ ψ => ?_) (fun a φ => ?_)
  · rw [map_add,map_add]
  · rw [map_smul,Algebra.smul_def,map_mul]
    rfl

/-- The linear map before applying extension-restriction adjunction. -/
def restrictedComparison (X : C) :
    F.obj X ⟶ (ModuleCat.restrictScalars (leftField F G χ)).obj
      ((ModuleCat.extendScalars (rightField F G χ)).obj (G.obj X)) := by
  let v := fun x => (exists_image F G χ X x).choose
  have hv (x : F.obj X) (φ : Dual K (G.obj X)) :
      form (rightField F G χ) (G.obj X) φ (v x) = χ (mixedCoeff F G X x φ) :=
    (exists_image F G χ X x).choose_spec φ
  refine ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (leftField F G χ)).obj
    ((ModuleCat.extendScalars (rightField F G χ)).obj (G.obj X)))
    { toFun := v, map_add' := ?_, map_smul' := ?_ }
  · intro x y
    change v (x + y) = v x + v y
    apply form_ext (rightField F G χ) (G.obj X)
    intro φ
    rw [map_add,hv,hv,hv,mixedCoeff_add,map_add]
  · intro a x
    change v (a • x) = leftField F G χ a • v x
    apply form_ext (rightField F G χ) (G.obj X)
    intro φ
    rw [map_smul,hv,hv,← source_mul,map_mul]
    rfl

/-- Component of the comparison, now linear over the common field. -/
def compareAt (X : C) :
    (ModuleCat.extendScalars (leftField F G χ)).obj (F.obj X) ⟶
      (ModuleCat.extendScalars (rightField F G χ)).obj (G.obj X) :=
  ((ModuleCat.extendRestrictScalarsAdj (leftField F G χ)).homEquiv _ _).symm
    (restrictedComparison F G χ X)

theorem compareAt_eval (X : C) (x : F.obj X) (φ : Dual K (G.obj X)) :
    form (rightField F G χ) (G.obj X) φ
      (compareAt F G χ X (vector (leftField F G χ) (F.obj X) x)) =
        χ (mixedCoeff F G X x φ) := by
  let e := (ModuleCat.extendRestrictScalarsAdj (leftField F G χ)).homEquiv (F.obj X)
    ((ModuleCat.extendScalars (rightField F G χ)).obj (G.obj X))
  have h : e (compareAt F G χ X) = restrictedComparison F G χ X := e.apply_symm_apply _
  change form _ _ φ (e (compareAt F G χ X) x) = _
  rw [h]
  exact (exists_image F G χ X x).choose_spec φ

/-- Natural transformation associated to an arbitrary field-valued
character of the mixed algebra. -/
def compareOver :
    F ⋙ ModuleCat.extendScalars (leftField F G χ) ⟶
      G ⋙ ModuleCat.extendScalars (rightField F G χ) where
  app := compareAt F G χ
  naturality X Y f := by
    apply vector_ext (leftField F G χ) (F.obj X)
    intro x
    apply form_ext (rightField F G χ) (G.obj Y)
    intro φ
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, Functor.comp_map, Functor.comp_map]
    erw [map_vector (leftField F G χ) _ _ (F.map f) x,compareAt_eval,mixedCoeff_map]
    exact (compareAt_eval F G χ X x (φ.comp (G.map f).hom)).symm.trans
      (LinearMap.congr_fun (form_map (rightField F G χ) _ _ (G.map f) φ).symm _)

end CatLib.MatrixCoefficient.Mixed
