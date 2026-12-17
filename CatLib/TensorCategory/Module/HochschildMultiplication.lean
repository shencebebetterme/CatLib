/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:50:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildKernel
public import CatLib.TensorCategory.Module.InternalCompositionElements

/-! # Multiplication on the canonical matrix coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom Opposite MonObj
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe v l
variable (k : Type l) [Field k] {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
  [MonoidalCategory C] [MonoidalCategory E] [MonoidalPreadditive C] [MonoidalLinear k C]
  [MonoidalLeftAction E C] [(actionRight E (𝟙_ C)).Additive] [(actionRight E (𝟙_ C)).Linear k]
  {A : E} (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A) [RigidCategory C]
  (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
  (e : D ≌ C) (o : T.tensor.obj ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod e.functor ⋙ tensor C)
local notation "H" => algebraKernel k h T e o
local notation "J" => T.tensor.obj

/-- Under the internal Hom adjunction the identity coefficient is ordinary dual evaluation. -/
theorem coefficient_eval (Y : D) :
    h.homEquiv ((H).coefficient Y) =
      o.hom.app (((e.functor.obj Y)ᘁ : C),Y) ≫ ε_ (e.functor.obj Y) ((e.functor.obj Y)ᘁ) := by
  let R := (e.functor.obj Y)ᘁ
  let L := tensorRightHomEquiv R (e.functor.obj Y) R (𝟙_ C)
  have he : L (ε_ (e.functor.obj Y) R) = (λ_ R).inv := by
    simpa [L] using tensorRightHomEquiv_whiskerRight_comp_evaluation (𝟙 R)
  have idc := ((H).equiv R Y).apply_symm_apply (𝟙 R)
  change (𝟙 R ≫ L (uncurry k h T e o R Y ((H).coefficient Y))) ≫ (λ_ R).hom = 𝟙 R at idc
  rw [Category.id_comp] at idc
  have eq : uncurry k h T e o R Y ((H).coefficient Y) = ε_ (e.functor.obj Y) R := by
    apply L.injective
    apply (cancel_mono (λ_ R).hom).mp
    rw [he,Iso.inv_hom_id,idc]
  have hval (p : (J).obj (R,Y) ⟶ A) : uncurry k h T e o R Y p = o.inv.app (R,Y) ≫ h.homEquiv p := by
    have ev : actingHomLinearEquiv k h _ p = h.homEquiv p := (h.homEquiv_eq p).symm
    simp only [uncurry,LinearEquiv.trans_apply,Linear.homCongr_apply,Iso.refl_hom,Category.comp_id,ev]
    rfl
  rw [hval] at eq
  apply (cancel_epi (o.inv.app (R,Y))).mp
  exact eq.trans ((o.app (R,Y)).inv_hom_id_assoc _).symm

/-- The product of two coefficient maps evaluates by contracting the inner pair first. -/
theorem coefficient_mul_eval (X Y : D) :
    h.homEquiv (((H).coefficient X ⊗ₘ (H).coefficient Y) ≫ μ[(endAlgebra h).X]) =
      (αₗ ((J).obj (((e.functor.obj X)ᘁ : C),X)) ((J).obj (((e.functor.obj Y)ᘁ : C),Y)) (𝟙_ C)).hom ≫
        ((J).obj (((e.functor.obj X)ᘁ : C),X)) ⊴ₗ
          (o.hom.app (((e.functor.obj Y)ᘁ : C),Y) ≫ ε_ (e.functor.obj Y) ((e.functor.obj Y)ᘁ)) ≫
        o.hom.app (((e.functor.obj X)ᘁ : C),X) ≫ ε_ (e.functor.obj X) ((e.functor.obj X)ᘁ) := by
  rw [show μ[(endAlgebra h).X] = composition h h h from rfl,homEquiv_composition,
    coefficient_eval k h T e o X,coefficient_eval k h T e o Y]
  rfl

end CatLib.InternalHochschild
