/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:27:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationDescent
public import CatLib.TensorCategory.Module.BalancedLeftAction
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.TensorStructure

/-! # Right translations detected by an inverse pairing

A nonzero pure tensor gives a faithful slice. In the finite tensor
setting the evaluation epimorphism replaces the direct summand of
a pure tensor used in the fusion case.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C M N : Type*} {D : Type v}
    [Category* C] [Category* M] [Category* N] [Category.{u} D]
    [MonoidalCategory C] [FiniteTensorCategory k D]
    [MonoidalLeftAction D N] [MonoidalRightAction C N] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory D C N] [b : BimoduleCategory C D M]
    [Abelian N] [Abelian M] [Linear k N] [Linear k M]
    (T : BimoduleTensorProduct.{u,v} k D C D N M D)

local notation "U" => T.tensor.obj
local notation "R" => b.rightTranslations

/-- A map acting by right translation on `M` acts by right translation on pure tensors. -/
theorem translateApp_map {X Y : D} (f : X ⟶ Y) (n : N) (m : M) :
    T.outer.translateApp ((R).map f) n m = (U).toFunctor.obj (n,m) ◁ f := by
  let := T.outer.rightLinear n
  apply (cancel_mono (T.outer.rightIso n m Y).hom).mp
  rw [T.outer.translateApp_right]
  exact (μᵣ_naturality_right ((U).second n) m f).symm

include T in
/-- If the left inverse pairing `N ⊠_C M ≃ D` exists, `D` acts faithfully on `M`. -/
theorem faithful_rightTranslations : (R).Faithful := by
  constructor
  intro X Y f g h
  let s := ModuleFunctor.regularAction D D
  let : s.IsEquivalence := (ModuleFunctor.regularEquivalence D D).isEquivalence_inverse
  apply s.map_injective
  apply ModuleFunctor.Hom.ext
  let (Z : D) : PreservesFiniteColimits (actionRight D Z) := inferInstanceAs
    (PreservesFiniteColimits (tensorRight Z))
  let (Z : D) : (actionRight D Z).Linear k := inferInstanceAs ((tensorRight Z).Linear k)
  change (show actionRight D X ⟶ actionRight D Y from (s.map f).hom) = (s.map g).hom
  apply T.toRelativeDeligneTensorProduct.natTrans_ext
  intro n m
  exact (T.translateApp_map f n m).symm.trans
    ((congrArg (fun a => T.outer.translateApp a n m) h).trans (T.translateApp_map g n m))

/-- If `n ⊠ −` is faithful for one `n`, every module transformation on `M`
between right translations comes from an actual morphism of `D`. -/
theorem full_rightTranslations (n : N) (faithful : ((U).second n).Faithful) : (R).Full := by
  let (Z : D) : PreservesFiniteColimits (MonoidalLeftAction.actionLeft D Z) :=
    inferInstanceAs (PreservesFiniteColimits (tensorLeft Z))
  let (Z : D) : (MonoidalLeftAction.actionLeft D Z).Linear k :=
    inferInstanceAs ((tensorLeft Z).Linear k)
  let (Z : D) : PreservesFiniteColimits (actionRight D Z) :=
    inferInstanceAs (PreservesFiniteColimits (tensorRight Z))
  let (Z : D) : (actionRight D Z).Linear k := inferInstanceAs ((tensorRight Z).Linear k)
  constructor
  intro X Y a
  obtain ⟨t, h⟩ := T.exists_translation a
  let s := ModuleFunctor.regularAction D D
  let : s.IsEquivalence := (ModuleFunctor.regularEquivalence D D).isEquivalence_inverse
  obtain ⟨f,hf⟩ := s.map_surjective (show s.obj X ⟶ s.obj Y from t)
  refine ⟨f, ModuleFunctor.Hom.ext (NatTrans.ext (funext fun m => ?_))⟩
  apply ((U).second n).map_injective
  apply (cancel_epi (T.outer.rightIso n m X).hom).mp
  have eq : (U).toFunctor.obj (n,m) ◁ f = T.outer.translateApp a n m := by
    exact (congrArg (fun z : s.obj X ⟶ s.obj Y => z.hom.app ((U).toFunctor.obj (n,m))) hf).trans
      (h n m)
  rw [← T.outer.translateApp_right, T.translateApp_map, eq, T.outer.translateApp_right]

end BimoduleTensorProduct


open MonoidalLeftAction

section
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [FiniteTensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

include k in
/-- Nonzero objects of a finite tensor category act faithfully. -/
theorem faithful_action_of_nonzero {X : C} (hX : ¬ IsZero X) : (actionLeft M X).Faithful where
  map_injective {Y Z} f g h := by
    let := RingCategory.simpleUnit (C := C) k
    let := (coevaluation_mono_evaluation_epi X (Xᘁ)
      (fun e => hX ((IsZero.iff_id_eq_zero X).mpr e))).2
    let := faithful_action_of_epi_unit (M := M) k (ε_ X (Xᘁ))
    apply (actionLeft M ((Xᘁ : C) ⊗ X)).map_injective
    change X ⊴ₗ f = X ⊴ₗ g at h
    change ((Xᘁ : C) ⊗ X) ⊴ₗ f = ((Xᘁ : C) ⊗ X) ⊴ₗ g
    rw [tensor_actionHomRight,tensor_actionHomRight,h]
end

namespace InverseBimoduleCategories
variable {k : Type*} [Field k] {C D M N : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction C N]
    [b : BimoduleCategory C D M] [BimoduleCategory D C N]
    (p : InverseBimoduleCategories.{v,u} k C D M N)

include p in
theorem nonzero_pair :
    ∃ m n, ¬ IsZero (p.left.tensor.obj.toFunctor.obj (m,n)) := by
  by_contra! h
  let := RingCategory.simpleUnit (C := C) k
  have e : 𝟙 (𝟭 C) = 0 :=
    p.left.toRelativeDeligneTensorProduct.natTrans_ext (fun m n => (h m n).eq_of_src _ _)
  exact id_nonzero (𝟙_ C) (NatTrans.congr_app e (𝟙_ C))

variable [LinearModuleCategory C M k]

/-- A nonzero value of the other pairing detects maps by the balanced universal property. -/
theorem faithful_slice {m : M} {n : N} (h : ¬ IsZero (p.left.tensor.obj.toFunctor.obj (m,n))) :
    (p.right.tensor.obj.second n).Faithful := by
  let := p.left.outer.rightLinear m
  exact p.right.toRelativeDeligneTensorProduct.faithful_second_of_action
    (fun a => ⟨LinearModuleCategory.rightExact_right (k := k) a,
      LinearModuleCategory.linear_right (k := k) a⟩)
    (fun X => ⟨(actionLeft_exact X).2,LinearModuleCategory.linear_left (k := k) X⟩)
    (p.left.tensor.obj.second m) (p.left.tensor.property.2 m) n
    (faithful_action_of_nonzero (k := k) h)

include p in
/-- The fully faithful part of the right-translation criterion needs
neither semisimplicity nor an algebraically closed base field. -/
theorem translations_fully_faithful :
    b.rightTranslations.Full ∧ b.rightTranslations.Faithful := by
  obtain ⟨m,n,h⟩ := p.nonzero_pair
  exact ⟨p.right.full_rightTranslations n (p.faithful_slice h),p.right.faithful_rightTranslations⟩

end InverseBimoduleCategories

end CatLib
