/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:40:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalancedFamily

/-! # Balancing on a product with a free module -/

@[expose] public section
noncomputable section
namespace CatLib.FreeBalanced
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical CategoryTheory.Prod TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
set_option maxRecDepth 4400
universe v u
open scoped MonoidalLeftAction MonoidalRightAction
open MonoidalLeftAction DeligneTensorProduct
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C L M N : Type*} [Category* C] [Category* L]
    [Category* M] [Category* N] [MonoidalCategory C]
    [Abelian C] [Linear k C] [Abelian L] [Linear k L] [Abelian M] [Linear k M]
    [Abelian N] [Linear k N] [MonoidalRightAction C N] [MonoidalLeftAction C L]
    {I : M ⥤ N}
variable (h : Free.{v,u} k C I)
    {W : Type u} [Category.{v} W] [Abelian W] [Linear k W]
    [LinearModuleCategory C L k]
    (V : RightExactBilinearFunctor k L M W)
local notation "J" => V.obj
local notation "R" => family h V
local notation "K" => h.prod.tensor.obj

local notation "S" => MonoidalRightAction.actionRight N
variable (t : ∀ X : C, rightExactLinear k N N (MonoidalRightAction.actionRight N X))

def pureBal (X : C) (l : L) :
    (K) ⋙ (S) X ⋙ (R).obj l ≅ (K) ⋙ (R).obj (X ⊙ₗ l) :=
  NatIso.ofComponents (fun p =>
    ((R).obj l).mapIso (αᵣ (I.obj p.2) p.1 X).symm ≪≫ cmp h V l (p.1 ⊗ X) p.2 ≪≫
      (J).mapIso ((αₗ p.1 X l).prod (Iso.refl p.2)) ≪≫ (cmp h V (X ⊙ₗ l) p.1 p.2).symm) (by
    rintro ⟨Y,m⟩ ⟨Z,n⟩ ⟨a,b⟩
    apply (cancel_mono (cmp h V (X ⊙ₗ l) Z n).hom).mp
    change (((R).obj l).map ((I.map b ⊙ᵣₘ a) ⊵ᵣ X) ≫
      ((R).obj l).map (αᵣ (I.obj n) Z X).inv ≫ (cmp h V l (Z ⊗ X) n).hom ≫
      (J).map ((αₗ Z X l).hom ×ₘ 𝟙 n) ≫ (cmp h V (X ⊙ₗ l) Z n).inv) ≫ _ =
      ((((R).obj l).map (αᵣ (I.obj m) Y X).inv ≫ (cmp h V l (Y ⊗ X) m).hom ≫
        (J).map ((αₗ Y X l).hom ×ₘ 𝟙 m) ≫ (cmp h V (X ⊙ₗ l) Y m).inv) ≫
        ((R).obj (X ⊙ₗ l)).map (I.map b ⊙ᵣₘ a)) ≫ _
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,cmp_map,Iso.inv_hom_id_assoc]
    rw [← ((R).obj l).map_comp_assoc,← MonoidalRightAction.actionHom_id,
      MonoidalRightAction.actionAssocIso_inv_naturality,((R).obj l).map_comp,
      Category.assoc,cmp_map_assoc,← (J).map_comp,← (J).map_comp]
    congr 3
    ext <;> simp [whiskerRight_actionHomLeft,-actionHomLeft_action])

def bal (X : C) (l : L) : (S) X ⋙ (R).obj l ≅ (R).obj (X ⊙ₗ l) :=
  h.prod.extendIsoTo (rightExactLinear_comp k W (t X) (rex h V l)) (rex h V _) (pureBal h V X l)

@[reassoc] theorem bal_app (X : C) (l : L) (Y : C) (m : M) :
    ((R).obj l).map (αᵣ (I.obj m) Y X).hom ≫
      (bal h V t X l).hom.app (I.obj m ⊙ᵣ Y) ≫ (cmp h V (X ⊙ₗ l) Y m).hom =
    (cmp h V l (Y ⊗ X) m).hom ≫ (J).map ((αₗ Y X l).hom ×ₘ 𝟙 m) := by
  change _ ≫ (bal h V t X l).hom.app ((K).obj (Y,m)) ≫ _ = _
  unfold bal
  rw [extendIsoTo_app]
  change _ ≫ (((R).obj l).map (αᵣ (I.obj m) Y X).inv ≫ _ ≫ _ ≫
    (cmp h V (X ⊙ₗ l) Y m).inv) ≫ _ = _
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← ((R).obj l).map_comp_assoc,Iso.hom_inv_id,CategoryTheory.Functor.map_id,Category.id_comp]
  rfl


@[reassoc] theorem bal_nat (X : C) (l : L) {n n' : N} (f : n ⟶ n') :
    ((R).obj l).map (f ⊵ᵣ X) ≫ (bal h V t X l).hom.app n' =
    (bal h V t X l).hom.app n ≫ ((R).obj (X ⊙ₗ l)).map f :=
  (bal h V t X l).hom.naturality f

@[reassoc] theorem bal_param {X Y : C} (a : X ⟶ Y) (l : L) (n : N) :
    ((R).obj l).map (n ⊴ᵣ a) ≫ (bal h V t Y l).hom.app n =
    (bal h V t X l).hom.app n ≫ ((R).map (a ⊵ₗ l)).app n := by
  let f : (S) X ⟶ (S) Y := (MonoidalRightAction.curriedAction C N).map a
  refine NatTrans.congr_app (h.prod.hom_ext (rightExactLinear_comp k W (t X) (rex h V l))
    (rex h V _) (a := Functor.whiskerRight f ((R).obj l) ≫ (bal h V t Y l).hom)
    (b := (bal h V t X l).hom ≫ (R).map (a ⊵ₗ l)) ?_) n
  rintro ⟨Z,m⟩
  let Zm := I.obj m ⊙ᵣ Z
  apply (cancel_epi (((R).obj l).map (αᵣ (I.obj m) Z X).hom)).mp
  apply (cancel_mono (cmp h V (Y ⊙ₗ l) Z m).hom).mp
  change (_ ≫ ((R).obj l).map (Zm ⊴ᵣ a) ≫ (bal h V t Y l).hom.app Zm) ≫ _ =
    (_ ≫ (bal h V t X l).hom.app Zm ≫ ((R).map (a ⊵ₗ l)).app Zm) ≫ _
  unfold Zm
  have p := MonoidalRightAction.actionAssocIso_hom_naturality (𝟙 (I.obj m)) (𝟙 Z) a
  simp only [id_tensorHom,MonoidalRightAction.id_actionHom,MonoidalRightAction.actionHomRight_id] at p
  rw [← ((R).obj l).map_comp_assoc,← p,((R).obj l).map_comp]
  simp only [Category.assoc,bal_app,cmp_param,bal_app_assoc]
  rw [show I.obj m ⊴ᵣ Z ◁ a = I.map (𝟙 m) ⊙ᵣₘ (Z ◁ a) by simp,cmp_map_assoc,
    ← (J).map_comp,← (J).map_comp]
  congr 2
  ext <;> simp


@[reassoc] theorem bal_second (X : C) {l r : L} (f : l ⟶ r) (n : N) :
    ((R).map f).app (n ⊙ᵣ X) ≫ (bal h V t X r).hom.app n =
    (bal h V t X l).hom.app n ≫ ((R).map (X ⊴ₗ f)).app n := by
  refine NatTrans.congr_app (h.prod.hom_ext (rightExactLinear_comp k W (t X) (rex h V l))
    (rex h V _) (a := Functor.whiskerLeft ((S) X) ((R).map f) ≫ (bal h V t X r).hom)
    (b := (bal h V t X l).hom ≫ (R).map (X ⊴ₗ f)) ?_) n
  rintro ⟨Z,m⟩
  let Zm := I.obj m ⊙ᵣ Z
  apply (cancel_epi (((R).obj l).map (αᵣ (I.obj m) Z X).hom)).mp
  apply (cancel_mono (cmp h V (X ⊙ₗ r) Z m).hom).mp
  change (_ ≫ ((R).map f).app (Zm ⊙ᵣ X) ≫ (bal h V t X r).hom.app Zm) ≫ _ =
    (_ ≫ (bal h V t X l).hom.app Zm ≫ ((R).map (X ⊴ₗ f)).app Zm) ≫ _
  unfold Zm
  rw [((R).map f).naturality_assoc]
  simp only [Category.assoc,bal_app,cmp_param,bal_app_assoc,cmp_param_assoc]
  rw [← (J).map_comp,← (J).map_comp]
  congr 2
  ext <;> simp

end CatLib.FreeBalanced
