/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:11:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.DiagonalForms
public import CatLib.TensorCategory.Module.ActionEnd.SimpleExtensions

/-! # The second layer of class functions via projective covers -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory.Abelian
universe w v
section
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

variable [IsAlgClosed k]
local notation "B" => SimpleProjectiveCovers.choose k M
local notation "P" => SimpleProjectiveCovers.obj B
local notation "p" => SimpleProjectiveCovers.π B
local notation "R" => rad k M


variable [HasExt.{w} M]

def splitDual (i : SimpleClass M) :
    Module.Dual k (P i ⟶ (cap k 2).obj (P i)) ≃ₗ[k]
      Module.Dual k (P i ⟶ (cap k 1).obj (P i)) × Ext.{w} i.rep i.rep 1 :=
  (pairLayer k i).dualMap.trans ((Module.dualProdDualEquivDual k _ _).symm.trans
    ((scalarLayer k i).dualMap.symm.prodCongr (selfExt k i)))

def splitFamily :
    (∀ i, Module.Dual k (P i ⟶ (cap k 2).obj (P i))) ≃ₗ[k]
      (∀ i, Module.Dual k (P i ⟶ (cap k 1).obj (P i))) ×
        (∀ i : SimpleClass M, Ext.{w} i.rep i.rep 1) :=
  (LinearEquiv.piCongrRight (fun i => splitDual k i)).trans
    { toFun := fun x => (fun i => (x i).1,fun i => (x i).2)
      invFun := fun x i => (x.1 i,x.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The length-two symmetric forms split into length-one forms and self-extensions. -/
def splitForms {N : RightExactLinearFunctor k M M} (d : NakayamaDuality N) :
    (tau k (stage k 2) ⟶ N) ≃ₗ[k] (tau k (stage k 1) ⟶ N) ×
      (∀ i : SimpleClass M, Ext.{w} i.rep i.rep 1) :=
  (diagonal k d le_rfl).trans ((splitFamily k).trans
    ((diagonal k d (by decide : 1 ≤ 2)).symm.prodCongr (LinearEquiv.refl k _)))

theorem splitDual_first (i : SimpleClass M)
    (x : Module.Dual k (P i ⟶ (cap k 2).obj (P i)))
    (y : Module.Dual k (P i ⟶ (cap k 1).obj (P i)))
    (h : ∀ f : P i ⟶ P i, x (f ≫ proj k 2 (P i)) = y (f ≫ proj k 1 (P i))) :
    splitDual k i x = (y,0) := by
  have e : (pairLayer k i).dualMap x = (Module.dualProdDualEquivDual k _ _)
      ((scalarLayer k i).dualMap y, (0 : Module.Dual k (P i ⟶ top k ((R).obj (P i))))) := by
    apply LinearMap.ext
    rintro ⟨a,z⟩
    obtain ⟨b,rfl⟩ := Projective.factors z (head k ((R).obj (P i)))
    change x (a • proj k 2 (P i) + (b ≫ head k _) ≫ middle k _) = y (a • proj k 1 (P i)) + 0
    have s := (stage_one k _).mp (tau_mem k (stage k 1) (P i))
    rw [assoc,middle_comp,← assoc b,← id_comp (proj k 2 (P i)),← Linear.smul_comp,id_comp,← Preadditive.add_comp,h,
      Preadditive.add_comp,assoc,kills k s,comp_zero,add_zero,Linear.smul_comp,id_comp,add_zero]
  simp only [splitDual,LinearEquiv.trans_apply,e,LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply,map_zero]

theorem splitForms_first {N : RightExactLinearFunctor k M M} (d : NakayamaDuality N)
    (x : tau k (stage k 2) ⟶ N) (y : tau k (stage k 1) ⟶ N)
    (h : quotient k (stage k 2) ≫ x = quotient k (stage k 1) ≫ y) :
    splitForms k d x = (y,0) := by
  have e : splitFamily k (diagonal k d le_rfl x) =
      (diagonal k d (by decide : 1 ≤ 2) y,0) := by
    have t (i : SimpleClass M) : splitDual k i (diagonal k d le_rfl x i) =
        (diagonal k d (by decide : 1 ≤ 2) y i,0) := by
      apply splitDual_first
      intro f
      have c : proj k 2 (P i) ≫ x.hom.app (P i) = proj k 1 (P i) ≫ y.hom.app (P i) :=
        congrArg (fun z => z.hom.app (P i)) h
      have a := d.natural (𝟙 (P i)) (proj k 2 (P i)) (x.hom.app (P i)) f
      have b := d.natural (𝟙 (P i)) (proj k 1 (P i)) (y.hom.app (P i)) f
      rw [N.obj.map_id,comp_id,id_comp,c] at a
      rw [N.obj.map_id,comp_id,id_comp] at b
      exact a.symm.trans b
    exact Prod.ext (funext fun i => congrArg Prod.fst (t i)) (funext fun i => congrArg Prod.snd (t i))
  simp only [splitForms,LinearEquiv.trans_apply,e,LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply]

end
open MonoidalCategory
variable {k : Type v} [Field k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M] [IsAlgClosed k]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (ex : IsExactModuleAction C M) (j : 𝟭 M ≅ Serre.relative h ex)
    [HasExt.{w} M]

/-- Shimizu, Theorem 6.10. The product on the right is the finite direct
sum indexed by the simple classes. There is no indecomposability assumption. -/
def secondLayer (j : 𝟭 M ≅ Serre.relative h ex) :
    functions k C M 2 ≃ₗ[k] functions k C M 1 ×
      (∀ i : SimpleClass M, Ext.{w} i.rep i.rep 1) :=
  (forms k C M ex (tau k (stage k 2))).trans
    ((splitForms k (nakayamaDuality h ex j)).trans
      ((forms k C M ex (tau k (stage k 1))).symm.prodCongr (LinearEquiv.refl k _)))

/-- The actual filtration inclusion becomes inclusion of the first summand. -/
theorem secondLayer_first (x : functions k C M 1) :
    secondLayer h ex j ((restrictEnd k C _ _ (monotone k (by decide : 1 ≤ 2))).hom ≫ x) =
      (x,0) := by
  let u := monotone k (M := M) (by decide : 1 ≤ 2)
  have f := (secondAdj k C M ex).homEquiv_naturality_left (restrict k _ _ u) x
  have w : quotient k (stage k 2) ≫ forms k C M ex (tau k (stage k 2))
      ((restrictEnd k C _ _ u).hom ≫ x) =
      quotient k (stage k 1) ≫ forms k C M ex (tau k (stage k 1)) x := by
    rw [show forms k C M ex (tau k (stage k 2)) ((restrictEnd k C _ _ u).hom ≫ x) =
        restrict k _ _ u ≫ forms k C M ex _ x from f,← assoc,restrict_fac]
  have e := splitForms_first k (nakayamaDuality h ex j) _ _ w
  simp only [secondLayer,LinearEquiv.trans_apply]
  erw [e,LinearEquiv.prodCongr_apply,LinearEquiv.symm_apply_apply,LinearEquiv.refl_apply]

end CatLib.Loewy
