/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:00:33 +08:00
-/
module

public import CatLib.TensorCategory.Module.CentralTranslationTensor
public import CatLib.TensorCategory.Module.TranslationDescent

/-!
# Descent of central comparisons

Balanced isomorphisms descend to natural isomorphisms on `M ⊠_D N`.
The center and action equations between right-exact linear functors
can all be tested on the pure tensors.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory MonoidalRightAction Limits Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u v

section
variable {k : Type*} [Field k] {D M N : Type*} [Category* D] [MonoidalCategory D]
    [Category* M] [Category* N] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [Abelian M] [Abelian N] [Linear k M] [Linear k N]
    {P : Type*} [Category* P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)

local notation "b" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

/-- Lift a balanced isomorphism on the pure tensors to the product category. -/
theorem exists_iso_of_restriction {Q : Type u} [Category.{v} Q] [Abelian Q] [Linear k Q]
    {F G : P ⥤ Q} [PreservesFiniteColimits F]
    [PreservesFiniteColimits G] [F.Linear k] [G.Linear k]
    (a : T.tensor.obj.postcompose F ≅ T.tensor.obj.postcompose G) :
    ∃ i : F ≅ G, ∀ m n, i.hom.app (b m n) = a.hom.hom.app (m,n) := by
  obtain ⟨s, hs⟩ := T.exists_natTrans_of_restriction a.hom
  obtain ⟨t, ht⟩ := T.exists_natTrans_of_restriction a.inv
  refine ⟨⟨s, t, T.natTrans_ext ?_, T.natTrans_ext ?_⟩, hs⟩
  · intro m n
    rw [NatTrans.comp_app, hs, ht]
    exact congrArg (fun g => g.hom.app (m,n)) a.hom_inv_id
  · intro m n
    rw [NatTrans.comp_app, ht, hs]
    exact congrArg (fun g => g.hom.app (m,n)) a.inv_hom_id

end

variable {k : Type*} [Field k] {D M N : Type*} [Category* D] [MonoidalCategory D]
    [Category* M] [Category* N] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [Abelian M] [Abelian N] [Linear k M] [Linear k N]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)

local notation "b" m:max n:max => T.tensor.obj.toFunctor.obj (m,n)

variable {C E : Type*} [Category* C] [Category* E] [MonoidalCategory C] [MonoidalCategory E]
    [MonoidalLeftAction C P] [MonoidalRightAction E P] [BimoduleCategory C E P]
    [∀ X : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft P X)]
    [∀ X : C, (MonoidalLeftAction.actionLeft P X).Linear k]
    [∀ Y : E, PreservesFiniteColimits (actionRight P Y)]
    [∀ Y : E, (actionRight P Y).Linear k]
    {F : Center C ⥤ Center E} [F.Monoidal]
    (i : ∀ Z : Center C, MonoidalLeftAction.actionLeft P Z.1 ≅ actionRight P (F.obj Z).1)

local notation "L" X:max => MonoidalLeftAction.actionLeft P X
local notation "R" Y:max => actionRight P Y

/-- Interchange `X · (p · Y) ⟶ (X · p) · Y` as a natural transformation. -/
def interchangeMap (X : C) (Y : E) : R Y ⋙ L X ⟶ L X ⋙ R Y where
  app p := μₗ (actionRight P Y) X p
  naturality _ _ f := μₗ_naturality_right (actionRight P Y) X f

/-- The central crossing `Z · (X · p) ⟶ X · (Z · p)` is natural in `p`. -/
def leftCrossing (Z : Center C) (X : C) : L X ⋙ L Z.1 ⟶ L Z.1 ⋙ L X where
  app p := (centralActionIso Z X p).hom
  naturality _ _ f := ModuleCentralFamily.centralActionIso_naturality Z X f

/-- Coherence with both actions, the central variable and tensor products
on the generators implies coherence everywhere. -/
def ofPureComparisons
    (natZ : ∀ {Z W : Center C} (f : Z ⟶ W) (m : M) (n : N), f.f ⊵ₗ (b m n) ≫
      (i W).hom.app (b m n) = (i Z).hom.app (b m n) ≫ (b m n) ⊴ᵣ (F.map f).f)
    (left : ∀ Z X m n, (i Z).hom.app (X ⊙ₗ (b m n)) =
      (centralActionIso Z X (b m n)).hom ≫ X ⊴ₗ (i Z).hom.app (b m n) ≫
        μₗ (actionRight P (F.obj Z).1) X (b m n))
    (right : ∀ Z Y m n,
      (i Z).hom.app ((b m n) ⊙ᵣ Y) ≫ (αᵣ (b m n) Y (F.obj Z).1).inv ≫
        (b m n) ⊴ᵣ ((F.obj Z).2.β Y).inv =
        μₗ (actionRight P Y) Z.1 (b m n) ≫ (i Z).hom.app (b m n) ⊵ᵣ Y ≫
          (αᵣ (b m n) (F.obj Z).1 Y).inv)
    (tensor : ∀ (Z W : Center C) m n,
      (αₗ Z.1 W.1 (b m n)).inv ≫ (i (Z ⊗ W)).hom.app (b m n) =
        Z.1 ⊴ₗ (i W).hom.app (b m n) ≫ μₗ (actionRight P (F.obj W).1) Z.1 (b m n) ≫
          (i Z).hom.app (b m n) ⊵ᵣ (F.obj W).1 ≫
            (αᵣ (b m n) (F.obj Z).1 (F.obj W).1).inv ≫
            (b m n) ⊴ᵣ (Functor.LaxMonoidal.μ F Z W).f) :
    CentralTranslationComparison P (F ⋙ CenterOpposite.functor E) := by
  refine CentralTranslationComparison.ofRightAction (fun Z => (i Z).app) (fun Z _ _ f =>
    (i Z).hom.naturality f) ?_ ?_ ?_ ?_
  · intro Z W f p
    let a : L Z.1 ⟶ R (F.obj W).1 :=
      (MonoidalLeftAction.curriedAction C P).map f.f ≫ (i W).hom
    let c : L Z.1 ⟶ R (F.obj W).1 := (i Z).hom ≫ (curriedAction E P).map (F.map f).f
    exact NatTrans.congr_app (T.natTrans_ext (α := a) (β := c) (natZ f)) p
  · intro Z X p
    let a : L X ⋙ L Z.1 ⟶ L X ⋙ R (F.obj Z).1 := Functor.whiskerLeft (L X) (i Z).hom
    let c : L X ⋙ L Z.1 ⟶ L X ⋙ R (F.obj Z).1 :=
      leftCrossing Z X ≫ Functor.whiskerRight (i Z).hom (L X) ≫ interchangeMap X (F.obj Z).1
    exact NatTrans.congr_app (T.natTrans_ext (α := a) (β := c) (left Z X)) p
  · intro Z Y p
    let U := (F.obj Z).1
    let α := (actionAssocNatIso E P).inv
    let a : R Y ⋙ L Z.1 ⟶ R (U ⊗ Y) := Functor.whiskerLeft (R Y) (i Z).hom ≫
      (α.app Y).app U ≫ (curriedAction E P).map ((F.obj Z).2.β Y).inv
    let c : R Y ⋙ L Z.1 ⟶ R (U ⊗ Y) := interchangeMap Z.1 Y ≫
      Functor.whiskerRight (i Z).hom (R Y) ≫ (α.app U).app Y
    exact NatTrans.congr_app (T.natTrans_ext (α := a) (β := c) (right Z Y)) p
  · intro Z W p
    let U := (F.obj Z).1
    let V := (F.obj W).1
    let a : L W.1 ⋙ L Z.1 ⟶ R (F.obj (Z ⊗ W)).1 :=
      ((MonoidalLeftAction.actionAssocNatIso C P).inv.app Z.1).app W.1 ≫ (i (Z ⊗ W)).hom
    let c : L W.1 ⋙ L Z.1 ⟶ R (F.obj (Z ⊗ W)).1 :=
      Functor.whiskerRight (i W).hom (L Z.1) ≫ interchangeMap Z.1 V ≫
      Functor.whiskerRight (i Z).hom (R V) ≫ ((actionAssocNatIso E P).inv.app U).app V ≫
      (curriedAction E P).map (Functor.LaxMonoidal.μ F Z W).f
    exact NatTrans.congr_app (T.natTrans_ext (α := a) (β := c) (tensor Z W)) p

end CatLib.RelativeDeligneTensorProduct
