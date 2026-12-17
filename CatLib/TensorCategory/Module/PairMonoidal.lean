/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:26:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairFunctor

/-! # Monoidality of translation followed by evaluation

The product of (X,F) and (Y,G) acts by applying F after G. Naturality
uses compatibility of module transformations with the lineator. The
associativity diagram reduces to `join_assoc` for the innermost functor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

namespace PairEvaluation
variable (k : Type*) [Field k] (C M : Type*) [Category* C] [FiniteMultitensorCategory k C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]

local notation "D" => DualModuleCategory C M k
local notation "A" => C × DualModuleCategory C M k
local notation "E" => RightExactLinearFunctor k M M
set_option quotPrecheck false
local notation "act" P:max => (P : A).2.unmop.obj.toFunctor

local notation "P₀" => pure k C M

omit [Abelian M] [Linear k M] [LinearModuleCategory C M k] in
private theorem id_app (G : ModuleFunctor C M M) (n : M) :
    (ModuleFunctor.Hom.hom (𝟙 G)).app n = 𝟙 _ := rfl

omit [LinearModuleCategory C M k] in
private theorem tensor_left {P Q : A} (f : P ⟶ Q) (U : A) (m : M) :
    (act P).map (f.1 ⊵ₗ pairObj U m) ≫ f.2.unmop.hom.hom.app (Q.1 ⊙ₗ pairObj U m) ≫
      (act Q).map (join Q.1 U.1 U.2.unmop.obj m) =
    (act P).map (join P.1 U.1 U.2.unmop.obj m) ≫
      (act P).map ((act U).map ((f.1 ▷ U.1) ⊵ₗ m)) ≫
      f.2.unmop.hom.hom.app ((act U).obj ((Q.1 ⊗ U.1) ⊙ₗ m)) := by
  have h := join_natural f.1 (𝟙 U.1) (𝟙 U.2.unmop.obj) (𝟙 m)
  simp only [id_actionHomLeft, (act U).map_id, id_app, Category.comp_id,
    actionHom_id, tensorHom_id] at h
  rw [← f.2.unmop.hom.hom.naturality, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  exact congrArg (fun t => (act P).map t ≫ _) h

omit [LinearModuleCategory C M k] in
private theorem tensor_right (P : A) {Q U : A} (f : Q ⟶ U) (m : M) :
    (act P).map (P.1 ⊴ₗ ((act Q).map (f.1 ⊵ₗ m) ≫ f.2.unmop.hom.hom.app (U.1 ⊙ₗ m))) ≫
      (act P).map (join P.1 U.1 U.2.unmop.obj m) =
    (act P).map (join P.1 Q.1 Q.2.unmop.obj m) ≫
      (act P).map ((act Q).map ((P.1 ◁ f.1) ⊵ₗ m)) ≫
      (act P).map (f.2.unmop.hom.hom.app ((P.1 ⊗ U.1) ⊙ₗ m)) := by
  have h := join_natural (𝟙 P.1) f.1 f.2.unmop.hom (𝟙 m)
  simp only [id_actionHom, actionHom_id, id_tensorHom] at h
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (act P).map h

omit [LinearModuleCategory C M k] in
private theorem tensor_assoc (P Q U : A) (m : M) :
    (act P).map (join P.1 Q.1 Q.2.unmop.obj (pairObj U m)) ≫
      (act P).map ((act Q).map (join (P.1 ⊗ Q.1) U.1 U.2.unmop.obj m)) ≫
      (act P).map ((act Q).map ((act U).map ((α_ P.1 Q.1 U.1).hom ⊵ₗ m))) =
    (act P).map (P.1 ⊴ₗ (act Q).map (join Q.1 U.1 U.2.unmop.obj m)) ≫
      (act P).map (join P.1 (Q.1 ⊗ U.1) (Q ⊗ U).2.unmop.obj m) := by
  simp only [← Functor.map_comp]
  apply congrArg (act P).map
  change (_ ≫ _) ≫ _ =
    _ ≫ (μₗ (act Q) P.1 ((act U).obj ((Q.1 ⊗ U.1) ⊙ₗ m)) ≫
      (act Q).map (μₗ (act U) P.1 ((Q.1 ⊗ U.1) ⊙ₗ m))) ≫
      (act Q).map ((act U).map (αₗ P.1 (Q.1 ⊗ U.1) m).inv)
  rw [Category.assoc, Category.assoc, μₗ_naturality_right_assoc]
  simp only [← Functor.map_comp, join, Category.assoc]
  have h := join_assoc P.1 Q.1 U.1 U.2.unmop.obj m
  simp only [← Functor.map_comp, join, Category.assoc] at h
  exact congrArg (fun f => μₗ (act Q) P.1 (Q.1 ⊙ₗ pairObj U m) ≫ (act Q).map f)
    h

private theorem comp_assoc_app (F G H : E) (m : M) :
    (α_ F G H).hom.hom.app m = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ ≫ F.obj.map (𝟙 (G.obj.obj (H.obj.obj m))) = 𝟙 _
  simp

instance pureMonoidal : (P₀).Monoidal := Functor.CoreMonoidal.toMonoidal {
  εIso := pureUnit k C M
  μIso := pureTensor k C M
  μIso_hom_natural_left := by
    intro P Q f U
    apply ObjectProperty.hom_ext
    ext m
    exact (Category.assoc _ _ _).trans (tensor_left k C M f U m)
  μIso_hom_natural_right := by
    intro Q U P f
    apply ObjectProperty.hom_ext
    ext m
    exact tensor_right k C M P f m
  associativity := by
    intro P Q U
    apply ObjectProperty.hom_ext
    ext m
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, comp_assoc_app,
      Category.id_comp]
    change _ ≫ _ ≫ (act P).map ((act Q).map ((act U).map ((α_ P.1 Q.1 U.1).hom ⊵ₗ m))) ≫
      𝟙 _ = _
    rw [Category.comp_id]
    exact tensor_assoc k C M P Q U m
  left_unitality := by
    intro P
    apply ObjectProperty.hom_ext
    ext m
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = (λₗ[C] (pairObj P m)).inv ≫
      join (𝟙_ C) P.1 P.2.unmop.obj m ≫ (act P).map ((λ_ P.1).hom ⊵ₗ m) ≫ 𝟙 _
    simp only [join, Category.comp_id, Category.assoc, μₗ_unitality_inv_assoc, leftUnitor_actionHom,
      ← Functor.map_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, (act P).map_id]
  right_unitality := by
    intro P
    apply ObjectProperty.hom_ext
    ext m
    change ((act P).map (P.1 ⊴ₗ 𝟙 m) ≫ 𝟙 _) ≫ 𝟙 _ =
      (act P).map (P.1 ⊴ₗ (λₗ[C] m).inv) ≫
      (act P).map (𝟙 _ ≫ (αₗ P.1 (𝟙_ C) m).inv) ≫ (act P).map ((ρ_ P.1).hom ⊵ₗ m) ≫ 𝟙 _
    simp only [Category.comp_id, Category.id_comp, rightUnitor_actionHom, ← Functor.map_comp,
      Iso.inv_hom_id_assoc, ← actionHomRight_comp, Iso.inv_hom_id, actionHomRight_id] }

end PairEvaluation
end CatLib.DualModuleCategory
