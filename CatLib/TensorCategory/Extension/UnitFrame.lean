/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:57:25 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularUnitChart

/-!
# Transport of the unit chart into a homogeneous presentation

The grading tags identify actions and products, but multiplication of
two tags still requires a comparison isomorphism. The tensor law below
keeps that comparison explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction TensorReassociation
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
variable {B M H : Type*} [Category* B] [Category* M] [Category* H] [MonoidalCategory B]
    (A : TensorReassociation H) (L : B → H ⥤ H)
    (u : ∀ {X Y : B}, (X ⟶ Y) → ∀ x : H, (L X).obj x ⟶ (L Y).obj x)
    (c : ∀ (X Y : B) (x : H), (L X).obj ((L Y).obj x) ⟶ (L (X ⊗ Y)).obj x)
    (l : ∀ (X : B) (x y : H), (L X).obj (A.tensor x y) ⟶ A.tensor ((L X).obj x) y)

/-- A marking identifies translation of the unit with the input category. -/
structure UnitFrame (J : B ⥤ H) (μ : ∀ X Y : B, A.tensor (J.obj X) (J.obj Y) ≅ J.obj (X ⊗ Y)) where
  v (X : B) : (L X).obj (J.obj (𝟙_ B)) ≅ J.obj X
  natural {X Y : B} (f : X ⟶ Y) : u f (J.obj (𝟙_ B)) ≫ (v Y).hom = (v X).hom ≫ J.map f
  tensor (X Y : B) :
    l X (J.obj (𝟙_ B)) (J.obj Y) ≫ A.right (v X).hom (J.obj Y) ≫ (μ X Y).hom =
      (L X).map ((μ (𝟙_ B) Y).hom ≫ J.map (λ_ Y).hom) ≫ (L X).map (v Y).inv ≫
        c X Y (J.obj (𝟙_ B)) ≫ (v (X ⊗ Y)).hom

variable [MonoidalLeftAction B M] [MonoidalRightAction B M] [BimoduleCategory B B M]
    {T : BalancedBifunctor B M M M} (r : T.OuterActions B B)
    (i : M ⥤ H)
local notation "t" => T.toFunctor

/-- A tag preserving the left lineator including its output relabelling. -/
structure LeftChart (p : ∀ x y, A.tensor (i.obj x) (i.obj y) ≅ i.obj ((t).obj (x,y))) where
  lift (X : B) (x : M) : (L X).obj (i.obj x) ≅ i.obj (X ⊙ₗ x)
  left {X Y : B} (f : X ⟶ Y) (x : M) : u f (i.obj x) ≫ (lift Y x).hom =
    (lift X x).hom ≫ i.map (f ⊵ₗ x)
  right (X : B) {x y : M} (f : x ⟶ y) : (L X).map (i.map f) ≫ (lift X y).hom =
    (lift X x).hom ≫ i.map (X ⊴ₗ f)
  assoc (X Y : B) (x : M) :
    c X Y (i.obj x) ≫ (lift (X ⊗ Y) x).hom =
      (L X).map (lift Y x).hom ≫ (lift X (Y ⊙ₗ x)).hom ≫ i.map (αₗ X Y x).inv
  product (X : B) (x y : M) :
    l X (i.obj x) (i.obj y) ≫ A.right (lift X x).hom (i.obj y) ≫ (p (X ⊙ₗ x) y).hom =
      (L X).map (p x y).hom ≫ (lift X ((t).obj (x,y))).hom ≫ i.map (r.leftIso X x y).hom

variable {A L u c l r i} {a : T.tripleLeft T ≅ T.tripleRight T}
    {V : B ⥤ M} (m : (ofMonoidal B).Comparison (reassociation a) V)
    (p : (reassociation a).Comparison A i)
    (z : LeftChart A L u c l r i (fun x y => p.μ x y))

def UnitChart.frame (w : UnitChart r V m.μ) : UnitFrame A L u c l (V ⋙ i) (m.comp p).μ := by
  let U := V.obj (𝟙_ B)
  refine ⟨fun X => z.lift X U ≪≫ i.mapIso (w.iso.app X), ?_, ?_⟩
  · intro X Y f
    have n : (f ⊵ₗ U) ≫ w.iso.hom.app Y = w.iso.hom.app X ≫ V.map f := w.iso.hom.naturality f
    change _ ≫ (z.lift Y U).hom ≫ i.map (w.iso.hom.app Y) =
      ((z.lift X U).hom ≫ i.map (w.iso.hom.app X)) ≫ i.map (V.map f)
    erw [reassoc_of% z.left,Category.assoc,← i.map_comp,n,i.map_comp]
  · intro X Y
    have n : A.right (i.map (w.iso.hom.app X)) (i.obj (V.obj Y)) ≫
        (p.μ (V.obj X) (V.obj Y)).hom =
      (p.μ (X ⊙ₗ U) (V.obj Y)).hom ≫ i.map ((T.first (V.obj Y)).map (w.iso.hom.app X)) :=
      p.natural_right (w.iso.hom.app X) (V.obj Y)
    change _ ≫ A.right ((z.lift X U).hom ≫ i.map (w.iso.hom.app X)) (i.obj (V.obj Y)) ≫
        (p.μ (V.obj X) (V.obj Y)).hom ≫ i.map (m.μ X Y).hom =
      (L X).map (((p.μ U (V.obj Y)).hom ≫ i.map (m.μ (𝟙_ B) Y).hom) ≫ i.map (V.map (λ_ Y).hom)) ≫
        (L X).map (i.map (w.iso.inv.app Y) ≫ (z.lift Y U).inv) ≫ c X Y (i.obj U) ≫
          (z.lift (X ⊗ Y) U).hom ≫ i.map (w.iso.hom.app (X ⊗ Y))
    erw [A.right_comp,Category.assoc,reassoc_of% n,reassoc_of% z.product,
      Category.assoc,← i.map_comp (m.μ (𝟙_ B) Y).hom,(L X).map_comp,(L X).map_comp,
      Category.assoc,Category.assoc,reassoc_of% z.assoc,
      ← (L X).map_comp_assoc (z.lift Y U).inv,Iso.inv_hom_id,(L X).map_id,Category.id_comp,
      reassoc_of% z.right,reassoc_of% z.right]
    simp only [← i.map_comp]
    erw [w.tensor]
    rfl

end CatLib.BalancedBifunctor
