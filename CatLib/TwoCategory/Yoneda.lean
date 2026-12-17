/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:04:46 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.Yoneda

/-! # The bicategorical Yoneda lemma

Evaluate a strong transformation at the identity. Its inverse sends
`y : F(X)` to the transformation `f ↦ F(f)(y)` with comparison cells
given by the pseudofunctor compositor.
-/

@[expose] public section
namespace CatLib.TwoCategory.Yoneda
open CategoryTheory Bicategory Bicategory.Opposite Opposite Pseudofunctor StrongTrans
universe w v u
variable {B : Type u} [Bicategory.{w,v} B] (X : B) (F : Bᵒᵖ ⥤ᵖ Cat.{w,v})
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Evaluation at `𝟙 X`, on strong transformations and modifications. -/
def evaluate : (yoneda₀ X ⟶ F) ⥤ F.obj (op X) where
  obj t := (t.app (op X)).toFunctor.obj (𝟙 X)
  map m := (m.as.app (op X)).toNatTrans.app (𝟙 X)

/-- The action of arrows into `X` on a fixed `y : F(X)`. -/
def action (y : F.obj (op X)) (A : Bᵒᵖ) : (unop A ⟶ X) ⥤ F.obj A where
  obj f := (F.map f.op).toFunctor.obj y
  map u := (F.map₂ (op2 u)).toNatTrans.app y
  map_id f := by rw [op2_id, F.map₂_id]; rfl
  map_comp u v := by rw [op2_comp, F.map₂_comp]; rfl

/-- Evaluate a 2-cell equality in `Cat` at an object of its source. -/
theorem atObj {A C : Cat.{w,v}} {f g : A ⟶ C} {u v : f ⟶ g} (e : u = v) (y : A) :
    u.toNatTrans.app y = v.toNatTrans.app y := congrArg (fun t => t.toNatTrans.app y) e

/-- The strong transformation represented by an object of the fiber. -/
def represent (y : F.obj (op X)) : yoneda₀ X ⟶ F where
  app A := (action X F y A).toCatHom
  naturality {A D} g := Cat.Hom.isoMk (NatIso.ofComponents
    (fun f => (Cat.Hom.toNatIso (F.mapComp (Quiver.Hom.op (show unop A ⟶ X from f)) g)).app y)
    (by
      intro f h u
      exact atObj (F.toOplax.mapComp_naturality_left (op2 u) g) y))
  naturality_naturality {A D g h} u := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext f
    exact atObj (F.toOplax.mapComp_naturality_right (Quiver.Hom.op (show unop A ⟶ X from f)) u) y
  naturality_id A := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext f
    have q := atObj (F.map₂_right_unitor (Quiver.Hom.op (show unop A ⟶ X from f))) y
    simpa [-Pseudofunctor.map₂_right_unitor] using! q.symm
  naturality_comp {A D E} g h := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext f
    have q := atObj (F.mapComp_assoc_right_hom (Quiver.Hom.op (show unop A ⟶ X from f)) g h) y
    simpa using! q

/-- A morphism of fibers acts pointwise by `F(f).map`. -/
def representFunctor : F.obj (op X) ⥤ (yoneda₀ X ⟶ F) where
  obj := represent X F
  map {y z} t := { as := {
    app A := NatTrans.toCatHom₂ {
      app f := (F.map (Quiver.Hom.op (show unop A ⟶ X from f))).toFunctor.map t
      naturality _ _ u := (F.map₂ (op2 u)).toNatTrans.naturality t |>.symm }
    naturality {A D} g := by
      apply Cat.Hom₂.ext
      apply NatTrans.ext
      funext f
      exact (F.mapComp (Quiver.Hom.op (show unop A ⟶ X from f)) g).hom.toNatTrans.naturality t } }
  map_id y := by ext; simp [represent, action]
  map_comp a b := by ext; simp

/-- Compare a transformation at an arrow with its value on the identity.
The source right unitor changes `f` to `f ≫ 𝟙 X`. -/
def compareAt (t : yoneda₀ X ⟶ F) (A : Bᵒᵖ) :
    t.app A ≅ (represent X F ((evaluate X F).obj t)).app A :=
  Cat.Hom.isoMk (NatIso.ofComponents (fun f =>
    (t.app A).toFunctor.mapIso (ρ_ (show unop A ⟶ X from f)).symm ≪≫
      (Cat.Hom.toNatIso (t.naturality (Quiver.Hom.op (show unop A ⟶ X from f)))).app (𝟙 X))
    (by
      intro f g u
      have q := atObj (t.naturality_naturality (op2 u)) (𝟙 X)
      simp only [Cat.Hom₂.comp_app] at q
      dsimp [represent, action]
      rw [← Category.assoc, ← Functor.map_comp, rightUnitor_inv_naturality,
        Functor.map_comp, Category.assoc, Category.assoc]
      exact congrArg (fun z => (t.app A).toFunctor.map (ρ_ f).inv ≫ z) q))

/-- The comparison commutes with restriction along every 1-cell. -/
def compare (t : yoneda₀ X ⟶ F) : t ≅ (representFunctor X F).obj ((evaluate X F).obj t) :=
  StrongTrans.isoMk (compareAt X F t) (by
    intro A D g
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext f
    have q := atObj (t.naturality_comp (Quiver.Hom.op (show unop A ⟶ X from f)) g) (𝟙 X)
    dsimp at q
    dsimp [representFunctor, represent, compareAt, evaluate, action]
    simp only [Category.assoc, Category.comp_id, Category.id_comp, Functor.map_comp] at q ⊢
    rw [q, ← Category.assoc, ← Functor.map_comp, rightUnitor_comp_inv,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (t.naturality g).hom.toNatTrans.naturality_assoc (ρ_ f).inv _)

/-- Evaluation followed by representation is naturally isomorphic to the identity. -/
def unit : 𝟭 (yoneda₀ X ⟶ F) ≅ evaluate X F ⋙ representFunctor X F :=
  NatIso.ofComponents (compare X F) (by
    intro t s m
    apply StrongTrans.homCategory.ext
    intro A
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext f
    have q := atObj (m.as.naturality (Quiver.Hom.op (show unop A ⟶ X from f))) (𝟙 X)
    dsimp [compare, compareAt, evaluate, representFunctor, represent, action]
    dsimp at q
    rw [Category.assoc, ← q, (m.as.app A).toNatTrans.naturality_assoc])

/-- Evaluation of the represented transformation uses the identity constraint of `F`. -/
def counit : representFunctor X F ⋙ evaluate X F ≅ 𝟭 (F.obj (op X)) :=
  Cat.Hom.toNatIso (F.mapId (op X))

/-- The bicategorical Yoneda equivalence at `X`, for Cat-valued pseudofunctors. -/
def equivalence : CategoryTheory.Equivalence (yoneda₀ X ⟶ F) (F.obj (op X)) :=
  CategoryTheory.Equivalence.mk (evaluate X F) (representFunctor X F) (unit X F) (counit X F)

/-- Postcomposition is an equivalence from the hom category to the
strong transformations between the two representable pseudofunctors. -/
theorem locallyEquivalent (Y : B) :
    (Bicategory.yoneda.mapFunctor X Y).IsEquivalence := by
  let E := equivalence X (yoneda₀ Y)
  let e : (𝟭 (X ⟶ Y)) ≅ postcomposing₂ X Y ⋙ evaluate X (yoneda₀ Y) :=
    NatIso.ofComponents (fun f => (λ_ f).symm) (by
      intro f g u
      exact leftUnitor_inv_naturality u)
  let : (postcomposing₂ X Y ⋙ E.functor).IsEquivalence := Functor.isEquivalence_of_iso e
  exact Functor.isEquivalence_of_comp_right (postcomposing₂ X Y) E.functor

end CatLib.TwoCategory.Yoneda
