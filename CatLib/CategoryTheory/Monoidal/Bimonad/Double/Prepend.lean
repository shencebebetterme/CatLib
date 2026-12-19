/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:10:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Monad

/-! # Central coactions on products with an independent first variable -/

@[expose] public section
noncomputable section
namespace CatLib.HopfDouble.Universal
open CategoryTheory MonoidalCategory Category
open scoped CategoryTheory.Prod
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type*} [Category* D] [RigidCategory C]
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

variable (p : Universal (𝟭 C) (𝟭 C)) (z : HalfBraiding p.obj)

/-- The first coefficient passes through the remaining arguments. -/
def through (X Y : C) : X ⊗ Y ⟶ X ⊗ Y ⊗ p.obj :=
  p.part.app X ▷ Y ≫ (α_ X p.obj Y).hom ≫ X ◁ (z.β Y).hom

omit [RigidCategory C] in
@[reassoc]
theorem through_natural (X : C) {Y Z : C} (g : Y ⟶ Z) :
    X ◁ g ≫ p.through z X Z = p.through z X Y ≫ X ◁ (g ▷ p.obj) := by
  unfold through
  erw [whisker_exchange_assoc,associator_naturality_right_assoc,
    ← whiskerLeft_comp,z.naturality,whiskerLeft_comp,assoc,assoc]
  rfl

def strand (Y N : C) : (Y ⊗ p.obj ⟶ N) ≃ (tensorRight Y ⟶ tensorRight N) :=
  ((z.β Y).homCongr (Iso.refl N)).symm.trans ((p.tensor Y).equiv N)

theorem strand_app {Y N : C} (f : Y ⊗ p.obj ⟶ N) (X : C) :
    (p.strand z Y N f).app X = p.through z X Y ≫ X ◁ f := by
  change (p.part.app X ▷ Y ≫ (α_ X p.obj Y).hom) ≫ X ◁ ((z.β Y).hom ≫ f ≫ 𝟙 N) = _
  simp only [comp_id,whiskerLeft_comp,assoc,through]

def prepend (T : D ⥤ C) : C × D ⥤ C := (𝟭 C).prod T ⋙ MonoidalCategory.tensor C

variable {T : D ⥤ C} {N : C}

def slice (f : Family (prepend T) (prepend T) N) (w : D) :
    tensorRight (T.obj w) ⟶ tensorRight (T.obj w ⊗ N) where
  app X := f.app (X,w) ≫ (α_ X (T.obj w) N).hom
  naturality X Y g := by
    have h := f.naturality (g ×ₘ 𝟙 w)
    change (g ⊗ₘ T.map (𝟙 w)) ≫ _ = _ ≫ (g ⊗ₘ T.map (𝟙 w)) ▷ N at h
    rw [T.map_id,tensorHom_id] at h
    change g ▷ T.obj w ≫ _ = _ ≫ g ▷ (T.obj w ⊗ N)
    rw [← assoc,h,assoc,associator_naturality_left,assoc]

def extract (f : Family (prepend T) (prepend T) N) :
    Family (T ⋙ tensorRight p.obj) T N where
  app w := (p.strand z _ _).symm (slice f w)
  naturality w w' g := by
    let b := fun v => (p.strand z _ _).symm (slice f v)
    have e (v : D) (X : C) :
        p.through z X (T.obj v) ≫ X ◁ b v = (slice f v).app X := by
      unfold b
      rw [← strand_app,Equiv.apply_symm_apply]
    change T.map g ▷ p.obj ≫ b w' = b w ≫ T.map g ▷ N
    apply (p.strand z _ _).injective
    ext X
    rw [strand_app,strand_app,whiskerLeft_comp,whiskerLeft_comp,← through_natural_assoc,e,← assoc,e]
    have h := f.naturality (𝟙 X ×ₘ g)
    change (𝟙 X ⊗ₘ T.map g) ≫ _ = _ ≫ (𝟙 X ⊗ₘ T.map g) ▷ N at h
    rw [id_tensorHom] at h
    dsimp only [slice]
    rw [← assoc,h,assoc,associator_naturality_middle,assoc]

def insert (b : Family (T ⋙ tensorRight p.obj) T N) :
    Family (prepend T) (prepend T) N where
  app w := (p.strand z _ _ (b.app w.2)).app w.1 ≫ (α_ w.1 (T.obj w.2) N).inv
  naturality w w' g := by
    have n : g.1 ▷ T.obj w.2 ≫ (p.strand z _ _ (b.app w.2)).app w'.1 =
        (p.strand z _ _ (b.app w.2)).app w.1 ≫ g.1 ▷ (T.obj w.2 ⊗ N) :=
      (p.strand z _ _ (b.app w.2)).naturality _
    have h : T.map g.2 ▷ p.obj ≫ b.app w'.2 = b.app w.2 ≫ T.map g.2 ▷ N := b.naturality _
    change (g.1 ⊗ₘ T.map g.2) ≫ _ ≫ _ = (_ ≫ _) ≫ (g.1 ⊗ₘ T.map g.2) ▷ N
    erw [tensorHom_def,comp_whiskerRight,assoc,strand_app,assoc,through_natural_assoc,
      ← whiskerLeft_comp_assoc,h,whiskerLeft_comp_assoc,← assoc (p.through _ _ _),
      ← strand_app,← assoc,n,assoc,associator_inv_naturality_middle,← assoc (g.1 ▷ _),
      associator_inv_naturality_left]
    simp only [assoc]

def prependEquiv (N : C) : Family (T ⋙ tensorRight p.obj) T N ≃
    Family (prepend T) (prepend T) N where
  toFun := p.insert z
  invFun := p.extract z
  left_inv b := by
    ext w
    apply (p.strand z (T.obj w) (T.obj w ⊗ N)).injective
    dsimp only [extract]
    erw [Equiv.apply_symm_apply]
    ext X
    simp only [slice,insert,assoc,Iso.inv_hom_id,comp_id]
    rfl
  right_inv f := by
    ext w
    dsimp only [insert,extract]
    erw [Equiv.apply_symm_apply]
    simp only [slice,assoc,Iso.hom_inv_id,comp_id]

/-- A first variable contributes its coefficient at the right end of the word. -/
def cons (q : Universal T T) : Universal (prepend T) (prepend T) where
  obj := q.obj ⊗ p.obj
  part := p.insert z (q.tensorPart p.obj)
  bij N := by
    let e := ((q.tensor p.obj).equiv N).trans (p.prependEquiv z N)
    suffices Family.post (p.insert z (q.tensorPart p.obj)) (N := N) = ⇑e by
      rw [this]
      exact e.bijective
    funext f
    ext w
    change (_ ≫ (α_ w.1 (T.obj w.2) _).inv) ≫ (w.1 ⊗ T.obj w.2) ◁ f =
      (p.strand z _ _ ((q.tensorPart p.obj).app w.2 ≫ T.obj w.2 ◁ f)).app w.1 ≫ _
    rw [strand_app,strand_app,whiskerLeft_comp,assoc,assoc,assoc,assoc,
      associator_inv_naturality_right]

theorem cons_app (q : Universal T T) (X : C) (w : D) :
    (p.cons z q).part.app (X,w) =
      p.through z X (T.obj w) ≫ X ◁ (q.part.app w ▷ p.obj ≫ (α_ _ _ _).hom) ≫
        (α_ X (T.obj w) _).inv := by
  dsimp only [cons,insert]
  rw [strand_app,assoc]
  rfl

end CatLib.HopfDouble.Universal
