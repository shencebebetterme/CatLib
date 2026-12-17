/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:05:40 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Comultiplication
public import Mathlib.RingTheory.Coalgebra.Basic

/-! # The end coalgebra of a lax and oplax monoidal functor

The two associativity diagrams of the functor prove coassociativity, and
the two unit diagrams on each side prove the counit identities. This
part of EGNO 7.23.11 needs neither separability nor the Frobenius laws.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd.Weak
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct MonoidalCategory.ExternalProduct

set_option backward.isDefEq.respectTransparency false
universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.LaxMonoidal] [F.OplaxMonoidal]

/-- The identity on three fibers before passing to the external endomorphism algebra. -/
theorem triple_naturality (a : End F) (X Y Z : C) :
    μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z ≫ a.asHom.app ((X ⊗ Y) ⊗ Z) ≫
      δ F (X ⊗ Y) Z ≫ δ F X Y ▷ F.obj Z ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom =
    (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) ≫
      a.asHom.app (X ⊗ (Y ⊗ Z)) ≫ δ F X (Y ⊗ Z) ≫ F.obj X ◁ δ F Y Z := by
  rw [Functor.OplaxMonoidal.associativity, ← a.asHom.naturality_assoc,
    Functor.LaxMonoidal.associativity_assoc]

variable [Abelian C] [Linear k C] [FiniteAbelianCategory k C]
    [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)]

theorem eval_left_iterate {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : End F ⊗[k] End F) :
    TensorProduct.map (TensorProduct.map (endEvaluation F X x) (endEvaluation F Y y))
        (endEvaluation F Z z) ((comul k F).rTensor (End F) t) =
      (δ F X Y ▷ F.obj Z).hom
        (TensorProduct.map (endEvaluation F (X ⊗ Y) ((μ F X Y).hom (x ⊗ₜ[k] y)))
          (endEvaluation F Z z) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, comul_apply]
    rfl

theorem eval_right_iterate {X Y Z : C} (x : F.obj X) (y : F.obj Y) (z : F.obj Z)
    (t : End F ⊗[k] End F) :
    TensorProduct.map (endEvaluation F X x)
        (TensorProduct.map (endEvaluation F Y y) (endEvaluation F Z z))
        ((comul k F).lTensor (End F) t) =
      (F.obj X ◁ δ F Y Z).hom
        (TensorProduct.map (endEvaluation F X x)
          (endEvaluation F (Y ⊗ Z) ((μ F Y Z).hom (y ⊗ₜ[k] z))) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, comul_apply]
    rfl

/-- The associator in the source disappears by naturality of the given endomorphism. -/
theorem coassoc (a : End F) :
    TensorProduct.assoc k (End F) (End F) (End F)
        ((comul k F).rTensor (End F) (comul k F a)) =
      (comul k F).lTensor (End F) (comul k F a) := by
  apply tensor_ext k F
  intro X Y Z x y z
  rw [TensorProduct.map_map_assoc, eval_left_iterate, eval_right_iterate, comul_apply, comul_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f ((x ⊗ₜ[k] y) ⊗ₜ[k] z))
    (triple_naturality k F a X Y Z)

omit [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)] in
theorem left_unit (a : End F) (X : C) :
    (λ_ (F.obj X)).inv ≫ ε F ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ a.asHom.app (𝟙_ C ⊗ X) ≫
        δ F (𝟙_ C) X ≫ η F ▷ F.obj X ≫ (λ_ (F.obj X)).hom = a.asHom.app X := by
  rw [Functor.LaxMonoidal.left_unitality_inv_assoc, a.asHom.naturality_assoc,
    Functor.OplaxMonoidal.left_unitality_hom, ← F.map_comp, Iso.inv_hom_id,
    F.map_id, Category.comp_id]

omit [Abelian C] [Linear k C] [FiniteAbelianCategory k C] [F.Additive] [F.Linear k]
    [PreservesFiniteLimits F] [∀ X, FiniteDimensional k (F.obj X)] in
theorem right_unit (a : End F) (X : C) :
    (ρ_ (F.obj X)).inv ≫ F.obj X ◁ ε F ≫ μ F X (𝟙_ C) ≫ a.asHom.app (X ⊗ 𝟙_ C) ≫
        δ F X (𝟙_ C) ≫ F.obj X ◁ η F ≫ (ρ_ (F.obj X)).hom = a.asHom.app X := by
  rw [Functor.LaxMonoidal.right_unitality_inv_assoc, a.asHom.naturality_assoc,
    Functor.OplaxMonoidal.right_unitality_hom, ← F.map_comp, Iso.inv_hom_id,
    F.map_id, Category.comp_id]

theorem left_contraction (a : End F) :
    (counit k F).rTensor (End F) (comul k F a) = 1 ⊗ₜ[k] a := by
  apply (TensorProduct.lid k (End F)).injective
  rw [TensorProduct.lid_tmul, one_smul]
  apply FiberEnd.ext k F
  intro X x
  have eval (t : End F ⊗[k] End F) :
      endEvaluation F X x (TensorProduct.lid k (End F) ((counit k F).rTensor (End F) t)) =
      (η F ▷ F.obj X ≫ (λ_ (F.obj X)).hom).hom
        (TensorProduct.map (endEvaluation F _ ((ε F).hom 1)) (endEvaluation F X x) t) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, TensorProduct.map_tmul]
      rfl
  rw [eval, comul_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) (left_unit k F a X)

theorem right_contraction (a : End F) :
    (counit k F).lTensor (End F) (comul k F a) = a ⊗ₜ[k] 1 := by
  apply (TensorProduct.rid k (End F)).injective
  rw [TensorProduct.rid_tmul, one_smul]
  apply FiberEnd.ext k F
  intro X x
  have eval (t : End F ⊗[k] End F) :
      endEvaluation F X x (TensorProduct.rid k (End F) ((counit k F).lTensor (End F) t)) =
      (F.obj X ◁ η F ≫ (ρ_ (F.obj X)).hom).hom
        (TensorProduct.map (endEvaluation F X x) (endEvaluation F _ ((ε F).hom 1)) t) := by
    induction t using TensorProduct.inductionOn with
    | add _ _ hu hv => simp only [map_add, hu, hv]
    | tmul u v =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, TensorProduct.map_tmul]
      rfl
  rw [eval, comul_apply]
  exact congrArg (fun f => ModuleCat.Hom.hom f x) (right_unit k F a X)

/-- The reconstructed coalgebra, retaining the endomorphism algebra on the same space. -/
@[instance_reducible] def coalgebra : Coalgebra k (End F) where
  comul := comul k F
  counit := counit k F
  coassoc := LinearMap.ext (coassoc k F)
  rTensor_counit_comp_comul := LinearMap.ext (left_contraction k F)
  lTensor_counit_comp_comul := LinearMap.ext (right_contraction k F)

end CatLib.FiberEnd.Weak
