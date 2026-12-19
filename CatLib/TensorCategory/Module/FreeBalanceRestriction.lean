/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 20:45:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.FreeBalanceCoherence

/-! # Recovering balanced transformations on a free module from the unit slice -/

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
    {B D : RightExactBalancedFunctor C N L W k}
local notation "K" => h.prod.tensor.obj
local notation "U" => B.obj.toFunctor
local notation "T" => D.obj.toFunctor
local notation "σ" => CategoryTheory.Prod.swap L M ⋙ I.prod (𝟭 L)
variable (a : (CategoryTheory.Prod.swap L M ⋙ I.prod (𝟭 L)) ⋙ B.obj.toFunctor ⟶
    (CategoryTheory.Prod.swap L M ⋙ I.prod (𝟭 L)) ⋙ D.obj.toFunctor)

omit [Abelian C] [Linear k C] [Abelian M] [Linear k M] in
@[reassoc] theorem slice_nat {l r : L} {m m' : M} (f : l ⟶ r) (b : m ⟶ m') :
    (U).map (I.map b ×ₘ f) ≫ a.app (r,m') = a.app (l,m) ≫ (T).map (I.map b ×ₘ f) :=
  a.naturality (f ×ₘ b)

def pureMap (l : L) :
    (K) ⋙ Prod.sectL N l ⋙ (U) ⟶ (K) ⋙ Prod.sectL N l ⋙ (T) where
  app p := (B.obj.balance (I.obj p.2) p.1 l).hom ≫ a.app (p.1 ⊙ₗ l,p.2) ≫
    (D.obj.balance (I.obj p.2) p.1 l).inv
  naturality := by
    rintro ⟨X,m⟩ ⟨Y,n⟩ ⟨b,f⟩
    apply (cancel_mono (D.obj.balance (I.obj n) Y l).hom).mp
    change ((U).map ((I.map f ⊙ᵣₘ b) ×ₘ 𝟙 l) ≫ (B.obj.balance (I.obj n) Y l).hom ≫
      a.app (Y ⊙ₗ l,n) ≫ (D.obj.balance (I.obj n) Y l).inv) ≫ _ =
      (((B.obj.balance (I.obj m) X l).hom ≫ a.app (X ⊙ₗ l,m) ≫
        (D.obj.balance (I.obj m) X l).inv) ≫ (T).map ((I.map f ⊙ᵣₘ b) ×ₘ 𝟙 l)) ≫ _
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,D.obj.naturality,Iso.inv_hom_id_assoc]
    rw [← Category.assoc,B.obj.naturality,Category.assoc,slice_nat]

def extend (l : L) : Prod.sectL N l ⋙ (U) ⟶ Prod.sectL N l ⋙ (T) :=
  h.prod.extendHom (B.property.1 l) (D.property.1 l) (pureMap h a l)

@[reassoc] theorem extend_app (X : C) (l : L) (m : M) :
    (extend h a l).app (I.obj m ⊙ᵣ X) ≫ (D.obj.balance (I.obj m) X l).hom =
    (B.obj.balance (I.obj m) X l).hom ≫ a.app (X ⊙ₗ l,m) := by
  change (extend h a l).app ((K).obj (X,m)) ≫ _ = _
  unfold extend
  rw [extendHom_app]
  change (_ ≫ _ ≫ (D.obj.balance (I.obj m) X l).inv) ≫ _ = _
  rw [Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem extend_second {l r : L} (f : l ⟶ r) (n : N) :
    (U).map (𝟙 n ×ₘ f) ≫ (extend h a r).app n = (extend h a l).app n ≫ (T).map (𝟙 n ×ₘ f) := by
  let g : Prod.sectL N l ⟶ Prod.sectL N r :=
    { app z := 𝟙 z ×ₘ f
      naturality _ _ b := by ext <;> simp }
  refine NatTrans.congr_app (h.prod.hom_ext (B.property.1 l) (D.property.1 r)
    (a := Functor.whiskerRight g (U) ≫ extend h a r)
    (b := extend h a l ≫ Functor.whiskerRight g (T)) ?_) n
  rintro ⟨X,m⟩
  let p := I.obj m ⊙ᵣ X
  change (U).map (𝟙 p ×ₘ f) ≫ (extend h a r).app p =
    (extend h a l).app p ≫ (T).map (𝟙 p ×ₘ f)
  unfold p
  apply (cancel_mono (D.obj.balance (I.obj m) X r).hom).mp
  have b := B.obj.naturality (𝟙 (I.obj m)) (𝟙 X) f
  have d := D.obj.naturality (𝟙 (I.obj m)) (𝟙 X) f
  have e := slice_nat a (X ⊴ₗ f) (𝟙 m)
  simp only [MonoidalRightAction.id_actionHom,MonoidalRightAction.actionHomRight_id,
    id_actionHom,CategoryTheory.Functor.map_id] at b d e
  rw [Category.assoc,extend_app,← Category.assoc,b,Category.assoc,e,Category.assoc,d,
    extend_app_assoc]
  simp

@[reassoc] theorem extend_first {n r : N} (b : n ⟶ r) (l : L) :
    (U).map (b ×ₘ 𝟙 l) ≫ (extend h a l).app r =
      (extend h a l).app n ≫ (T).map (b ×ₘ 𝟙 l) :=
  (extend h a l).naturality b

def extendNat : (U) ⟶ (T) where
  app p := (extend h a p.2).app p.1
  naturality := by
    rintro ⟨n,l⟩ ⟨r,z⟩ ⟨b,f⟩
    change (U).map (b ×ₘ f) ≫ (extend h a z).app r =
      (extend h a l).app n ≫ (T).map (b ×ₘ f)
    rw [show b ×ₘ f = (b ×ₘ 𝟙 l) ≫ (𝟙 r ×ₘ f) by ext <;> simp,
      CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp,
      Category.assoc,extend_second,extend_first_assoc]

theorem extend_unit (l : L) (m : M) :
    (extend h a l).app (I.obj m) = a.app (l,m) := by
  have e := slice_nat a (λₗ[C] l).hom (𝟙 m)
  rw [CategoryTheory.Functor.map_id] at e
  apply (cancel_epi ((U).mapIso ((ρᵣ[C] (I.obj m)).prod (Iso.refl l))).hom).mp
  change (U).map ((ρᵣ[C] (I.obj m)).hom ×ₘ 𝟙 l) ≫ _ = (U).map ((ρᵣ[C] (I.obj m)).hom ×ₘ 𝟙 l) ≫ _
  rw [extend_first,← B.obj.unit,← D.obj.unit,Category.assoc,e,extend_app_assoc]

variable (t : ∀ X : C, rightExactLinear k N N (MonoidalRightAction.actionRight N X))

def balanceMap (B : RightExactBalancedFunctor C N L W k) (X : C) (l : L) :
    MonoidalRightAction.actionRight N X ⋙ Prod.sectL N l ⋙ B.obj.toFunctor ⟶
      Prod.sectL N (X ⊙ₗ l) ⋙ B.obj.toFunctor where
  app n := (B.obj.balance n X l).hom
  naturality _ _ f := by simpa using! B.obj.naturality f (𝟙 X) (𝟙 l)

include t in
theorem extend_comm (X : C) (l : L) (n : N) :
    (B.obj.balance n X l).hom ≫ (extend h a (X ⊙ₗ l)).app n =
    (extend h a l).app (n ⊙ᵣ X) ≫ (D.obj.balance n X l).hom := by
  refine NatTrans.congr_app (h.prod.hom_ext (rightExactLinear_comp k W (t X) (B.property.1 l))
    (D.property.1 _) (a := balanceMap B X l ≫ extend h a (X ⊙ₗ l))
    (b := Functor.whiskerLeft (MonoidalRightAction.actionRight N X) (extend h a l) ≫
      balanceMap D X l) ?_) n
  rintro ⟨Z,m⟩
  let p := I.obj m ⊙ᵣ Z
  change (B.obj.balance p X l).hom ≫ (extend h a (X ⊙ₗ l)).app p =
    (extend h a l).app (p ⊙ᵣ X) ≫ (D.obj.balance p X l).hom
  unfold p
  apply (cancel_epi ((U).mapIso ((αᵣ (I.obj m) Z X).prod (Iso.refl l))).hom).mp
  apply (cancel_mono (D.obj.balance (I.obj m) Z (X ⊙ₗ l)).hom).mp
  have e := slice_nat a (αₗ Z X l).hom (𝟙 m)
  simp only [CategoryTheory.Functor.map_id] at e
  simp only [Functor.mapIso_hom,Iso.prod_hom,Iso.refl_hom,Category.assoc,extend_app,extend_first_assoc,D.obj.associativity,extend_app_assoc]
  rw [reassoc_of% B.obj.associativity,e]
  simp

def extendBalanced : B ⟶ D :=
  ⟨⟨extendNat h a,fun n X l => extend_comm h a t X l n⟩⟩

include h in
theorem determined {f g : B ⟶ D}
    (e : ∀ (l : L) (m : M), f.hom.hom.app (I.obj m,l) = g.hom.hom.app (I.obj m,l)) :
    f = g := by
  apply ObjectProperty.hom_ext
  apply BalancedBifunctor.Hom.ext
  ext ⟨n,l⟩
  refine NatTrans.congr_app (h.prod.hom_ext (B.property.1 l) (D.property.1 l)
    (a := Functor.whiskerLeft (Prod.sectL N l) f.hom.hom)
    (b := Functor.whiskerLeft (Prod.sectL N l) g.hom.hom) ?_) n
  rintro ⟨X,m⟩
  change f.hom.hom.app (I.obj m ⊙ᵣ X,l) = g.hom.hom.app (I.obj m ⊙ᵣ X,l)
  apply (cancel_mono (D.obj.balance (I.obj m) X l).hom).mp
  rw [← f.hom.comm,← g.hom.comm,e]

end CatLib.FreeBalanced
