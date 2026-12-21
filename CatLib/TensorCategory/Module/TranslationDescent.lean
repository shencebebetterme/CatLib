/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:23:40 +08:00
-/
module

public import CatLib.TensorCategory.Module.InvertibleBimoduleCategory
public import CatLib.TensorCategory.Module.RelativeDeligneDominance

/-!
# Descending transformations of right translations

For a balanced product `T : N × M ⥤ P` with outer actions, a module
transformation `a : R_X ⟶ R_Y` on `M` acts at `T(n,m)` by applying
`T(n,−)` to `a m` and conjugating by the right lineators. Compatibility
with the middle action gives descent and the interchange square gives
equivariance for the remaining left action.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalRightAction Limits
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

namespace BalancedBifunctor.OuterActions
variable {C D E N M P : Type*} [Category* C] [Category* D] [Category* E]
    [Category* N] [Category* M] [Category* P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [MonoidalLeftAction D M]
    [MonoidalRightAction E M] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D N] [b : BimoduleCategory D E M] [BimoduleCategory C E P]
    {B : BalancedBifunctor D N M P} (A : B.OuterActions C E)
    {X Y : E} (a : b.rightTranslations.obj X ⟶ b.rightTranslations.obj Y)

/-- The right comparison `B(n,m) · X ≅ B(n,m · X)` with its outer action fixed. -/
def rightIso (n : N) (m : M) (X : E) :
    B.toFunctor.obj (n,m) ⊙ᵣ X ≅ B.toFunctor.obj (n,m ⊙ᵣ X) :=
  letI := A.rightLinear n
  Functor.RightLinear.μᵣIso (B.second n) m X

/-- The left comparison `Z · B(n,m) ≅ B(Z · n,m)`. -/
def leftIso (Z : C) (n : N) (m : M) :
    Z ⊙ₗ B.toFunctor.obj (n,m) ≅ B.toFunctor.obj (Z ⊙ₗ n,m) :=
  letI := A.leftLinear m
  Functor.LeftLinear.μₗIso (B.first m) Z n

/-- The value of `id ⊠ a` at the exterior product of `n` and `m`. -/
def translateApp (n : N) (m : M) :
    B.toFunctor.obj (n,m) ⊙ᵣ X ⟶ B.toFunctor.obj (n,m) ⊙ᵣ Y :=
  (A.rightIso n m X).hom ≫ (B.second n).map (a.hom.app m) ≫ (A.rightIso n m Y).inv

@[reassoc] theorem translateApp_right (n : N) (m : M) :
    A.translateApp a n m ≫ (A.rightIso n m Y).hom =
      (A.rightIso n m X).hom ≫ (B.second n).map (a.hom.app m) := by
  simp only [translateApp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc] theorem translateApp_first {n n' : N} (f : n ⟶ n') (m : M) :
    (B.first m).map f ⊵ᵣ X ≫ A.translateApp a n' m =
      A.translateApp a n m ≫ (B.first m).map f ⊵ᵣ Y := by
  apply (cancel_mono (A.rightIso n' m Y).hom).mp
  rw [Category.assoc, Category.assoc, translateApp_right]
  have nat (Z : E) : (B.first m).map f ⊵ᵣ Z ≫ (A.rightIso n' m Z).hom =
      (A.rightIso n m Z).hom ≫ (B.first (m ⊙ᵣ Z)).map f := A.right_naturality f m Z
  erw [← Category.assoc, nat, nat, Category.assoc, ← Category.assoc (A.translateApp ..), translateApp_right, Category.assoc]
  congr 1
  change B.toFunctor.map (f ×ₘ 𝟙 _) ≫ B.toFunctor.map (𝟙 _ ×ₘ a.hom.app m) =
    B.toFunctor.map (𝟙 _ ×ₘ a.hom.app m) ≫ B.toFunctor.map (f ×ₘ 𝟙 _)
  rw [← B.toFunctor.map_comp, ← B.toFunctor.map_comp]
  exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (by simp))

@[reassoc] theorem translateApp_second (n : N) {m m' : M} (g : m ⟶ m') :
    (B.second n).map g ⊵ᵣ X ≫ A.translateApp a n m' =
      A.translateApp a n m ≫ (B.second n).map g ⊵ᵣ Y := by
  apply (cancel_mono (A.rightIso n m' Y).hom).mp
  rw [Category.assoc, Category.assoc, translateApp_right]
  let := A.rightLinear n
  have nat (Z : E) : (B.second n).map g ⊵ᵣ Z ≫ (A.rightIso n m' Z).hom =
      (A.rightIso n m Z).hom ≫ (B.second n).map (g ⊵ᵣ Z) := μᵣ_naturality_left (B.second n) g Z
  erw [← Category.assoc, nat, nat, Category.assoc, ← Category.assoc (A.translateApp ..), translateApp_right, Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun f => (A.rightIso n m X).hom ≫ (B.second n).map f) (a.hom.naturality g)

theorem translateApp_balanced (n : N) (d : D) (m : M) :
    (B.balance n d m).hom ⊵ᵣ X ≫ A.translateApp a n (d ⊙ₗ m) =
      A.translateApp a (n ⊙ᵣ d) m ≫ (B.balance n d m).hom ⊵ᵣ Y := by
  apply (cancel_mono (A.rightIso n (d ⊙ₗ m) Y).hom).mp
  rw [Category.assoc, Category.assoc, translateApp_right]
  have w (Z : E) : (B.balance n d m).hom ⊵ᵣ Z ≫ (A.rightIso n (d ⊙ₗ m) Z).hom =
      (A.rightIso (n ⊙ᵣ d) m Z).hom ≫ (B.balance n d (m ⊙ᵣ Z)).hom ≫
        (B.second n).map (μₗ (actionRight M Z) d m) := (A.balance_right n d m Z).symm
  erw [← Category.assoc, w, w, Category.assoc, ← Category.assoc (A.translateApp ..), translateApp_right, Category.assoc, Category.assoc, ← (B.second n).map_comp]
  have c : μₗ (actionRight M X) d m ≫ a.hom.app (d ⊙ₗ m) =
      d ⊴ₗ a.hom.app m ≫ μₗ (actionRight M Y) d m := a.comm d m
  erw [c, (B.second n).map_comp]
  have e := B.naturality (𝟙 n) (𝟙 d) (a.hom.app m)
  simp only [actionHom_id, id_actionHomLeft, MonoidalLeftAction.id_actionHom] at e
  have e' : (B.second (n ⊙ᵣ d)).map (a.hom.app m) ≫ (B.balance n d (m ⊙ᵣ Y)).hom =
      (B.balance n d (m ⊙ᵣ X)).hom ≫ (B.second n).map (d ⊴ₗ a.hom.app m) := e
  erw [← Category.assoc ((B.second (n ⊙ᵣ d)).map _), e', Category.assoc]

/-- A left-equivariant map of right translations gives a balanced transformation
between their pullbacks along `B`. -/
def translate : B.postcompose (actionRight P X) ⟶ B.postcompose (actionRight P Y) where
  hom := {
    app := fun p => A.translateApp a p.1 p.2
    naturality := by
      rintro ⟨n,m⟩ ⟨n',m'⟩ g
      have eq : B.toFunctor.map g = (B.first m).map g.1 ≫ (B.second n').map g.2 := by
        change _ = B.toFunctor.map (g.1 ×ₘ 𝟙 m) ≫ B.toFunctor.map (𝟙 n' ×ₘ g.2)
        rw [← B.toFunctor.map_comp]
        exact congrArg B.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (by simp))
      change B.toFunctor.map g ⊵ᵣ X ≫ A.translateApp a n' m' =
        A.translateApp a n m ≫ B.toFunctor.map g ⊵ᵣ Y
      rw [eq, comp_actionHomLeft, comp_actionHomLeft, Category.assoc, translateApp_second,
        ← Category.assoc, translateApp_first, Category.assoc] }
  comm := A.translateApp_balanced a

/-- On a pure object, a transformation with the prescribed values
commutes with the left action. This uses the interchange of the two
outer lineators. -/
theorem translate_left (t : actionRight P X ⟶ actionRight P Y)
    (h : ∀ n m, t.app (B.toFunctor.obj (n,m)) = A.translateApp a n m)
    (Z : C) (n : N) (m : M) :
    μₗ (actionRight P X) Z (B.toFunctor.obj (n,m)) ≫ t.app (Z ⊙ₗ B.toFunctor.obj (n,m)) =
      Z ⊴ₗ t.app (B.toFunctor.obj (n,m)) ≫ μₗ (actionRight P Y) Z (B.toFunctor.obj (n,m)) := by
  have wh (U : E) : μₗ (actionRight P U) Z (B.toFunctor.obj (n,m)) ≫
      (A.leftIso Z n m).hom ⊵ᵣ U ≫ (A.rightIso (Z ⊙ₗ n) m U).hom =
      Z ⊴ₗ (A.rightIso n m U).hom ≫ (A.leftIso Z n (m ⊙ᵣ U)).hom := A.interchange Z n m U
  have nat : (A.leftIso Z n m).hom ⊵ᵣ X ≫ t.app (B.toFunctor.obj (Z ⊙ₗ n,m)) =
      t.app (Z ⊙ₗ B.toFunctor.obj (n,m)) ≫ (A.leftIso Z n m).hom ⊵ᵣ Y :=
    t.naturality (A.leftIso Z n m).hom
  have l : Z ⊴ₗ (B.second n).map (a.hom.app m) ≫ (A.leftIso Z n (m ⊙ᵣ Y)).hom =
      (A.leftIso Z n (m ⊙ᵣ X)).hom ≫ (B.second (Z ⊙ₗ n)).map (a.hom.app m) :=
    A.left_naturality Z n (a.hom.app m)
  apply (cancel_mono ((A.leftIso Z n m).hom ⊵ᵣ Y)).mp
  rw [Category.assoc, ← nat, h, h]
  apply (cancel_mono (A.rightIso (Z ⊙ₗ n) m Y).hom).mp
  simp only [Category.assoc, translateApp_right]
  erw [reassoc_of% wh, wh, ← Category.assoc (Z ⊴ₗ A.translateApp a n m),
    ← MonoidalLeftAction.actionHomRight_comp, translateApp_right,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc, l]

end BalancedBifunctor.OuterActions

namespace RelativeDeligneTensorProduct
section
variable {k : Type*} [Field k] {D N M : Type*} [Category* D] [MonoidalCategory D]
    [Category* N] [Category* M] [MonoidalRightAction D N] [MonoidalLeftAction D M]
    [Abelian N] [Abelian M] [Linear k N] [Linear k M]
    {P : Type*} [Category* P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := N) (N := M) (P := P) k)

/-- Balanced transformations between restrictions of two right-exact functors
lift to genuine natural transformations with the prescribed components. -/
theorem exists_natTrans_of_restriction {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q]
    {F G : P ⥤ Q} [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] [F.Linear k] [G.Linear k]
    (a : T.tensor.obj.postcompose F ⟶ T.tensor.obj.postcompose G) :
    ∃ t : F ⟶ G, ∀ n m, t.app (T.tensor.obj.toFunctor.obj (n,m)) = a.hom.app (n,m) := by
  let R := relativeDeligneRestriction Q k T.tensor
  let := T.universal Q
  let F' : RightExactLinearFunctor k P Q := ⟨F, inferInstanceAs (PreservesFiniteColimits F), inferInstance⟩
  let G' : RightExactLinearFunctor k P Q := ⟨G, inferInstanceAs (PreservesFiniteColimits G), inferInstance⟩
  obtain ⟨t, ht⟩ := R.map_surjective (ObjectProperty.homMk a : R.obj F' ⟶ R.obj G')
  exact ⟨t.hom, fun n m => congrArg (fun b : R.obj F' ⟶ R.obj G' => b.hom.hom.app (n,m)) ht⟩

end

variable {k : Type*} [Field k] {D N M : Type*} [Category* D] [MonoidalCategory D]
    [Category* N] [Category* M] [MonoidalRightAction D N] [MonoidalLeftAction D M]
    [Abelian N] [Abelian M] [Linear k N] [Linear k M]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := N) (N := M) (P := P) k)

variable {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C P]

/-- The left lineator square for a natural transformation can be tested
on pure tensors because both sides are natural in the product variable. -/
theorem isModuleNatTrans_of_tensor {F G : P ⥤ P} [F.LeftLinear C] [G.LeftLinear C]
    [PreservesFiniteColimits F] [PreservesFiniteColimits G] [F.Linear k] [G.Linear k]
    [∀ X : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P X)]
    [∀ X : C, (MonoidalLeftAction.actionLeft P X).Linear k]
    (t : F ⟶ G) (h : ∀ (Z : C) n m, let p := T.tensor.obj.toFunctor.obj (n,m)
      μₗ F Z p ≫ t.app (Z ⊙ₗ p) = Z ⊴ₗ t.app p ≫ μₗ G Z p) :
    IsModuleNatTrans C t := by
  intro Z p
  let L := MonoidalLeftAction.actionLeft P Z
  let a : F ⋙ L ⟶ L ⋙ G := {
    app q := μₗ F Z q ≫ t.app (Z ⊙ₗ q)
    naturality := by
      intro q r f
      change Z ⊴ₗ F.map f ≫ _ = _ ≫ G.map (Z ⊴ₗ f)
      rw [μₗ_naturality_right_assoc, Category.assoc, t.naturality] }
  let b : F ⋙ L ⟶ L ⋙ G := {
    app q := Z ⊴ₗ t.app q ≫ μₗ G Z q
    naturality := by
      intro q r f
      change Z ⊴ₗ F.map f ≫ _ = _ ≫ G.map (Z ⊴ₗ f)
      rw [← Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, t.naturality,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc, μₗ_naturality_right, Category.assoc] }
  exact NatTrans.congr_app (T.natTrans_ext (α := a) (β := b) (h Z)) p

end RelativeDeligneTensorProduct

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C D E N M : Type*} {P : Type u}
    [Category* C] [Category* D] [Category* E]
    [Category* N] [Category* M] [Category.{v} P]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C N] [MonoidalRightAction D N] [MonoidalLeftAction D M]
    [MonoidalRightAction E M] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D N] [b : BimoduleCategory D E M] [c : BimoduleCategory C E P]
    [Abelian N] [Abelian M] [Linear k N] [Linear k M] [Abelian P] [Linear k P]
    (T : BimoduleTensorProduct.{v,u} k C D E N M P)
    [∀ Z : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P Z)]
    [∀ Z : C, (MonoidalLeftAction.actionLeft P Z).Linear k]
    [∀ Z : E, PreservesFiniteColimits (actionRight P Z)]
    [∀ Z : E, (actionRight P Z).Linear k]

/-- A module transformation `a : R_X ⟶ R_Y` descends to a module transformation
on `N ⊠_D M`. Its component on `n ⊠ m` is `id_n ⊠ a_m` via the right lineators. -/
theorem exists_translation {X Y : E} (a : b.rightTranslations.obj X ⟶ b.rightTranslations.obj Y) :
    ∃ t : c.rightTranslations.obj X ⟶ c.rightTranslations.obj Y, ∀ n m,
      t.hom.app (T.tensor.obj.toFunctor.obj (n,m)) = T.outer.translateApp a n m := by
  obtain ⟨t,h⟩ := T.toRelativeDeligneTensorProduct.exists_natTrans_of_restriction
    (T.outer.translate a)
  have l : IsModuleNatTrans C t :=
    T.toRelativeDeligneTensorProduct.isModuleNatTrans_of_tensor t (T.outer.translate_left a t h)
  exact ⟨⟨t,l⟩, h⟩

end BimoduleTensorProduct
end CatLib
