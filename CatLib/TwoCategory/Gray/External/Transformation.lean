/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:08 +08:00
-/
module

public import CatLib.TwoCategory.Gray.External.Linear
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-! # Equivariant strong transformations and modifications

For strictly equivariant pseudofunctors the action comparison is
an equality of pseudofunctors. We use heterogeneous equality to compare
the components and naturality 2-cells over the identified objects.
In the square for a pair `(f,g)` the two tensorators occur in opposite
directions.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.External
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

variable {A M N : Type*} [Bicategory A] [Bicategory M] [Bicategory N]
    [Strict A] [Strict M] [Strict N] {G : MonoidStructure A}
    {L : LeftAction G M} {K : LeftAction G N} {F H : Linear L K}

/-- Apply the target action to the naturality square of a strong transformation. -/
def actedSquare (t : Pseudofunctor.StrongTrans F.functor H.functor)
    {a b : A} {x y : M} (f : a ⟶ b) (g : x ⟶ y) :
    K.act.map (X := (a,F.functor.obj x)) (Y := (b,F.functor.obj y)) (f,F.functor.map g) ≫
      K.act.map (X := (b,F.functor.obj y)) (Y := (b,H.functor.obj y)) (𝟙 b,t.app y) ≅
    K.act.map (X := (a,F.functor.obj x)) (Y := (a,H.functor.obj x)) (𝟙 a,t.app x) ≫
      K.act.map (X := (a,H.functor.obj x)) (Y := (b,H.functor.obj y)) (f,H.functor.map g) :=
  (K.act.mapComp (a := (a,F.functor.obj x)) (b := (b,F.functor.obj y))
    (c := (b,H.functor.obj y)) (f,F.functor.map g) (𝟙 b,t.app y)).symm ≪≫
  K.act.map₂Iso (((ρ_ f) ≪≫ (λ_ f).symm).prod (t.naturality g)) ≪≫
  K.act.mapComp (a := (a,F.functor.obj x)) (b := (a,H.functor.obj x))
    (c := (b,H.functor.obj y)) (𝟙 a,t.app x) (f,H.functor.map g)

/-- A pseudonatural transformation whose components and naturality
squares commute strictly with the action. -/
structure Transformation (F H : Linear L K) where
  /-- Ordinary pseudonatural transformation. -/
  trans : Pseudofunctor.StrongTrans F.functor H.functor
  /-- Components satisfy `t(ax) = a t(x)`. -/
  app (a : A) (x : M) :
    HEq (trans.app (L.act.obj (a,x)))
      (K.act.map (X := (a,F.functor.obj x)) (Y := (a,H.functor.obj x)) (𝟙 a,trans.app x))
  /-- The same compatibility for naturality 2-cells, including both compositors. -/
  square {a b : A} {x y : M} (f : a ⟶ b) (g : x ⟶ y) :
    HEq (trans.naturality (L.act.map (X := (a,x)) (Y := (b,y)) (f,g)))
      (actedSquare (F := F) (H := H) trans f g)

/-- An equivariant modification satisfies `d(ax) = a d(x)` as 2-cells. -/
structure Modification (t u : Transformation F H) where
  /-- Modification of the underlying strong transformations. -/
  modif : Pseudofunctor.StrongTrans.Modification t.trans u.trans
  /-- The action preserves its components. -/
  app (a : A) (x : M) :
    HEq (modif.app (L.act.obj (a,x)))
      (K.act.map₂ (a := (a,F.functor.obj x)) (b := (a,H.functor.obj x))
        (f := (𝟙 a,t.trans.app x)) (g := (𝟙 a,u.trans.app x)) (𝟙 (𝟙 a) ×ₘ modif.app x))

omit [Strict N] in
theorem identity_heq {a b c d : N} {f : a ⟶ b} {g : c ⟶ d}
    (p : a = c) (q : b = d) (h : HEq f g) : HEq (𝟙 f) (𝟙 g) := by
  subst c d
  cases h
  rfl

/-- The identity modification on an equivariant transformation is equivariant. -/
def Modification.id (t : Transformation F H) : Modification t t where
  modif := Pseudofunctor.StrongTrans.Modification.id _
  app a x := by
    change HEq (𝟙 _) (K.act.map₂ (𝟙 _))
    rw [K.act.map₂_id]
    exact identity_heq (F.comm_obj a x) (H.comm_obj a x) (t.app a x)

omit [Strict N] in
theorem comp_heq {a b c d : N} {f g k : a ⟶ b} {f' g' k' : c ⟶ d}
    {u : f ⟶ g} {v : g ⟶ k} {u' : f' ⟶ g'} {v' : g' ⟶ k'}
    (p : a = c) (q : b = d) (s : HEq f f') (t : HEq g g') (w : HEq k k')
    (i : HEq u u') (j : HEq v v') : HEq (u ≫ v) (u' ≫ v') := by
  subst c d
  cases s
  cases t
  cases w
  cases i
  cases j
  rfl

/-- Vertical composition of equivariant modifications is the ambient
vertical composition on every component. -/
def Modification.comp {s t u : Transformation F H} (d : Modification s t)
    (e : Modification t u) : Modification s u where
  modif := Pseudofunctor.StrongTrans.Modification.vcomp d.modif e.modif
  app a x := by
    have h := comp_heq (F.comm_obj a x) (H.comm_obj a x) (s.app a x) (t.app a x) (u.app a x)
      (d.app a x) (e.app a x)
    rw [← K.act.map₂_comp] at h
    have p : (𝟙 (𝟙 a) ×ₘ d.modif.app x) ≫ (𝟙 (𝟙 a) ×ₘ e.modif.app x) =
        (𝟙 (𝟙 a) ×ₘ (d.modif.app x ≫ e.modif.app x)) := by
      exact Prod.ext (Category.id_comp _) rfl
    erw [p] at h
    exact h

omit [Strict N] in
theorem transport_heq {a b c d : N} {f f' : a ⟶ b} {g g' : c ⟶ d}
    {s : f ≅ f'} {t : g ≅ g'} (p : a = c) (q : b = d) (h : HEq f g)
    (hs : IsIdentity s) (ht : IsIdentity t) : HEq s t := by
  subst c d
  cases h
  obtain ⟨rfl,rfl⟩ := hs
  obtain ⟨rfl,rfl⟩ := ht
  rfl

omit [Strict A] [Strict N] in
theorem map_heq {P Q : A ⥤ᵖ N} (p : P = Q) {a b : A} (f : a ⟶ b) :
    HEq (P.map f) (Q.map f) := by subst Q; rfl

theorem identity_square {a b : N} (f : a ⟶ b) :
    IsIdentity ((ρ_ f) ≪≫ (λ_ f).symm) := by
  rw [Strict.rightUnitor_eqToIso, Strict.leftUnitor_eqToIso]
  exact IsIdentity.trans ⟨(Strict.comp_id f), rfl⟩ ⟨(Strict.id_comp f).symm, rfl⟩

/-- The identity pseudonatural transformation is equivariant. -/
def Transformation.id (F : Linear L K) : Transformation F F where
  trans := Pseudofunctor.StrongTrans.id _
  app a x := by
    change HEq (𝟙 (F.functor.obj (L.act.obj (a,x))))
      (K.act.map (𝟙 (a,F.functor.obj x)))
    rw [(K.cubical.normal _).choose, F.comm_obj]
  square {a b x y} f g := by
    apply transport_heq (F.comm_obj a x) (F.comm_obj b y)
    · change HEq (_ ≫ 𝟙 _) (_ ≫ K.act.map (𝟙 (b,F.functor.obj y)))
      rw [(K.cubical.normal _).choose, Category.comp_id, Category.comp_id]
      exact map_heq F.comm (show (a,x) ⟶ (b,y) from (f,g))
    · exact identity_square _
    · have u := (K.cubical.snd f (F.functor.map g) (𝟙 b))
      have v := K.cubical.fst (𝟙 (F.functor.obj x)) f (F.functor.map g)
      exact IsIdentity.trans ⟨u.choose.symm, congrArg Iso.symm u.choose_spec⟩
        ((((identity_square f).prod (identity_square (F.functor.map g))).map K.act).trans v)

end CatLib.TwoCategory.Gray.External
