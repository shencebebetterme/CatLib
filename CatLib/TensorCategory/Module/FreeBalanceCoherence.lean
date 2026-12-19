/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:43:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalance

/-! # Coherence for the balanced extension on a free module -/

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


open MonoidalRightAction

theorem bal_unit (l : L) (n : N) :
    (bal h V t (𝟙_ C) l).hom.app n ≫ ((R).map (λₗ[C] l).hom).app n =
      ((R).obj l).map (ρᵣ[C] n).hom := by
  let f : (S) (𝟙_ C) ⟶ 𝟭 N :=
    { app m := (ρᵣ[C] m).hom
      naturality _ _ a := (MonoidalRightAction.actionUnitIso_hom_naturality a).symm }
  refine Eq.trans (NatTrans.congr_app (h.prod.hom_ext (rightExactLinear_comp k W (t _) (rex h V l))
    (rex h V l) (a := (bal h V t (𝟙_ C) l).hom ≫ (R).map (λₗ[C] l).hom)
    (b := Functor.whiskerRight f ((R).obj l) ≫ ((R).obj l).leftUnitor.hom) ?_) n) ?_
  case refine_2 => simp [f]
  rintro ⟨Z,m⟩
  dsimp only [NatTrans.comp_app,Functor.whiskerRight_app,Functor.leftUnitor_hom_app,f]
  erw [Category.comp_id]
  apply (cancel_epi (((R).obj l).map (αᵣ (I.obj m) Z (𝟙_ C)).hom)).mp
  apply (cancel_mono (cmp h V l Z m).hom).mp
  change (_ ≫ (bal h V t _ l).hom.app (I.obj m ⊙ᵣ Z) ≫
    ((R).map (λₗ[C] l).hom).app (I.obj m ⊙ᵣ Z)) ≫ _ =
    (_ ≫ ((R).obj l).map (ρᵣ[C] (I.obj m ⊙ᵣ Z)).hom) ≫ _
  rw [← ((R).obj l).map_comp,← actionHom_rightUnitor,
    show I.obj m ⊴ᵣ (ρ_ Z).hom = I.map (𝟙 m) ⊙ᵣₘ (ρ_ Z).hom by simp,cmp_map,
    Category.assoc,Category.assoc,cmp_param,bal_app_assoc,← (J).map_comp]
  congr 2
  ext <;> simp [rightUnitor_actionHom]

theorem bal_assoc (X Y : C) (l : L) (n : N) :
    ((R).obj l).map (αᵣ n X Y).hom ≫ (bal h V t Y l).hom.app (n ⊙ᵣ X) ≫
      (bal h V t X (Y ⊙ₗ l)).hom.app n =
    (bal h V t (X ⊗ Y) l).hom.app n ≫ ((R).map (αₗ X Y l).hom).app n := by
  let f : (S) (X ⊗ Y) ⟶ (S) X ⋙ (S) Y :=
    { app m := (αᵣ m X Y).hom
      naturality m m' a := by
        simp }
  refine NatTrans.congr_app (h.prod.hom_ext (rightExactLinear_comp k W (t _) (rex h V l))
    (rex h V _) (a := Functor.whiskerRight f ((R).obj l) ≫
      Functor.whiskerLeft ((S) X) (bal h V t Y l).hom ≫ (bal h V t X (Y ⊙ₗ l)).hom)
    (b := (bal h V t (X ⊗ Y) l).hom ≫ (R).map (αₗ X Y l).hom) ?_) n
  rintro ⟨Z,m⟩
  let p := I.obj m ⊙ᵣ Z
  change ((R).obj l).map (αᵣ p X Y).hom ≫ (bal h V t Y l).hom.app (p ⊙ᵣ X) ≫
      (bal h V t X (Y ⊙ₗ l)).hom.app p =
    (bal h V t (X ⊗ Y) l).hom.app p ≫ ((R).map (αₗ X Y l).hom).app p
  unfold p
  apply (cancel_epi (((R).obj l).map (αᵣ (I.obj m) Z (X ⊗ Y)).hom)).mp
  apply (cancel_epi (((R).obj l).map (I.obj m ⊴ᵣ (α_ Z X Y).hom))).mp
  apply (cancel_mono (cmp h V (X ⊙ₗ Y ⊙ₗ l) Z m).hom).mp
  rw [← ((R).obj l).map_comp_assoc,← ((R).obj l).map_comp_assoc,
    Category.assoc (_ ⊴ᵣ _),actionHom_associator,CategoryTheory.Functor.map_comp]
  simp only [Category.assoc,bal_nat_assoc,bal_app_assoc,bal_app,cmp_param]
  rw [show I.obj m ⊴ᵣ (α_ Z X Y).hom = I.map (𝟙 m) ⊙ᵣₘ (α_ Z X Y).hom by simp,
    cmp_map_assoc]
  simp only [← (J).map_comp]
  congr 2
  ext <;> simp

abbrev pair := Functor.uncurry.obj (R).flip

theorem pair_map {n n' : N} {l l' : L} (a : n ⟶ n') (b : l ⟶ l') :
    (pair h V).map (a ×ₘ b) = ((R).obj l).map a ≫ ((R).map b).app n' := rfl

def balanced : BalancedBifunctor C N L W where
  toFunctor := pair h V
  balance n X l := (bal h V t X l).app n
  naturality {n n'} {X X'} {l l'} a b c := by
    simp only [pair_map,Iso.app_hom,Category.assoc,bal_second,MonoidalRightAction.actionHom_def,
      MonoidalLeftAction.actionHom_def,CategoryTheory.Functor.map_comp,NatTrans.comp_app,
      bal_param_assoc,bal_nat_assoc,NatTrans.naturality_assoc]
  unit n l := by
    simpa only [pair_map,Iso.app_hom,CategoryTheory.Functor.map_id,NatTrans.id_app,
      Category.id_comp,Category.comp_id] using! bal_unit h V t l n
  associativity n X Y l := by
    simpa only [pair_map,Iso.app_hom,CategoryTheory.Functor.map_id,NatTrans.id_app,
      Category.id_comp,Category.comp_id] using! bal_assoc h V t X Y l n

def tensor [RigidCategory C] : RightExactBalancedFunctor C N L W k := by
  refine ⟨balanced h V t,fun l => ?_,fun n => ?_⟩
  · have e : Prod.sectL N l ⋙ pair h V = (R).obj l := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro a b f
      change ((R).obj l).map f ≫ ((R).map (𝟙 l)).app b = _
      simp
    change rightExactLinear k N W (Prod.sectL N l ⋙ pair h V)
    rw [e]
    exact rex h V l
  · have e : Prod.sectR n L ⋙ pair h V = (R).flip.obj n := by
      refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
      intro a b f
      change ((R).obj a).map (𝟙 n) ≫ ((R).map f).app n = _
      simp
    change rightExactLinear k L W (Prod.sectR n L ⋙ pair h V)
    rw [e]
    exact rex_flip h V n

end CatLib.FreeBalanced
