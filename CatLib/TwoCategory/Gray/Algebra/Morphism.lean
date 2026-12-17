/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:57:25 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Basic

/-! # Strong algebra maps and maps of internal left modules

An action comparison is oriented from `r ≫ h` to `(f ⊗ h) ≫ s`.
The associativity square uses both compositors of the tensor
pseudofunctor. Taking the two regular modules recovers the
multiplicativity square of a strong algebra map. For module maps
compare Décoppet, *Rigid and Separable Algebras in Fusion 2-Categories*,
Definitions 1.3.2–1.3.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)
    {A A' X Y : B}

namespace MonoidStructure

/-- Tensor two parallel 2-cells. -/
def cell {f f' : A ⟶ A'} {h h' : X ⟶ Y} (u : f ⟶ f') (v : h ⟶ h') :
    G.map f h ⟶ G.map f' h' :=
  G.tensor.map₂ (a := (A,X)) (b := (A',Y)) (f := (f,h)) (g := (f',h')) (u ×ₘ v)

/-- Tensor two 2-isomorphisms. -/
def cellIso {f f' : A ⟶ A'} {h h' : X ⟶ Y} (u : f ≅ f') (v : h ≅ h') :
    G.map f h ≅ G.map f' h' :=
  G.tensor.map₂Iso (a := (A,X)) (b := (A',Y)) (f := (f,h)) (g := (f',h')) (u.prod v)

@[simp] theorem cell_id (f : A ⟶ A') (h : X ⟶ Y) :
    G.cell (𝟙 f) (𝟙 h) = 𝟙 (G.map f h) :=
  G.tensor.map₂_id (a := (A,X)) (b := (A',Y)) (f,h)

theorem cell_comp {f f' f'' : A ⟶ A'} {h h' h'' : X ⟶ Y}
    (u : f ⟶ f') (u' : f' ⟶ f'') (v : h ⟶ h') (v' : h' ⟶ h'') :
    G.cell (u ≫ u') (v ≫ v') = G.cell u v ≫ G.cell u' v' :=
  G.tensor.map₂_comp (a := (A,X)) (b := (A',Y)) (f := (f,h)) (g := (f',h'))
    (h := (f'',h'')) (u ×ₘ v) (u' ×ₘ v')

/-- Comparison between tensoring composites and composing tensors. -/
def split {C D : B} (f : A ⟶ A') (g : X ⟶ Y) (k : A' ⟶ C) (l : Y ⟶ D) :
    G.map (f ≫ k) (g ≫ l) ≅ G.map f g ≫ G.map k l :=
  G.tensor.mapComp (a := (A,X)) (b := (A',Y)) (c := (C,D)) (f,g) (k,l)

theorem left_inv (h : X ⟶ Y) : h ≫ eqToHom (G.left_obj Y).symm =
    eqToHom (G.left_obj X).symm ≫ G.L G.unit h := by
  apply (cancel_mono (eqToHom (G.left_obj Y))).mp
  simp [G.map_left]

theorem right_inv (h : X ⟶ Y) : h ≫ eqToHom (G.right_obj Y).symm =
    eqToHom (G.right_obj X).symm ≫ G.R h G.unit := by
  apply (cancel_mono (eqToHom (G.right_obj Y))).mp
  simp [G.map_right]

end MonoidStructure

namespace Pasting

variable {U V : B} {f : A ⟶ A'} {h : X ⟶ Y}

/-- Paste a square in the first slot, moving the second wire from the
last step to the first. -/
def slot₁ {v : U ⟶ A} {w : U ⟶ V} {k : V ⟶ A'} (e : v ≫ f ≅ w ≫ k)
    (h : X ⟶ Y) : G.R v X ≫ G.map f h ≅ G.map w h ≫ G.R k Y :=
  (G.split v (𝟙 X) f h).symm ≪≫ eqToIso (by rw [Category.id_comp]) ≪≫
    G.cellIso e (Iso.refl h) ≪≫ eqToIso (by rw [Category.comp_id]) ≪≫
    G.split w h k (𝟙 Y)

/-- Paste a square in the second slot, moving the first wire from the
last step to the first. -/
def slot₂ (f : A ⟶ A') {v : U ⟶ X} {w : U ⟶ V} {k : V ⟶ Y} (e : v ≫ h ≅ w ≫ k) :
    G.L A v ≫ G.map f h ≅ G.map f w ≫ G.L A' k :=
  (G.split (𝟙 A) v f h).symm ≪≫ eqToIso (by rw [Category.id_comp]) ≪≫
    G.cellIso (Iso.refl f) e ≪≫ eqToIso (by rw [Category.comp_id]) ≪≫
    G.split f w (𝟙 A') k

variable {m : G.obj A A ⟶ A} {m' : G.obj A' A' ⟶ A'}
    {i : G.unit ⟶ A} {i' : G.unit ⟶ A'}
    {r : G.obj A X ⟶ X} {s : G.obj A' Y ⟶ Y}

/-- Move the two maps across the last action using its structural 2-cell. -/
def acrossLast (v : r ≫ h ≅ G.map f h ≫ s) :
    last G r ≫ G.map f h ≅ G.map (G.map f f) h ≫ last G s :=
  pre (G.α A A X) (slot₂ G f v) (Category.assoc ..) (by
    unfold last
    rw [← Category.assoc, G.map_assoc, Category.assoc])

/-- Preserve multiplication first, then reassociate in the target. -/
def targetAssoc (u : m ≫ f ≅ G.map f f ≫ m') (v : r ≫ h ≅ G.map f h ≫ s)
    (b : Assoc G m' s) :
    first G m X ≫ r ≫ h ≅ G.map (G.map f f) h ≫ last G s ≫ s :=
  whiskerLeftIso _ v ≪≫ post (slot₁ G u h) s (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso _ b

/-- Reassociate in the source, then preserve the two actions. -/
def sourceAssoc (a : Assoc G m r) (v : r ≫ h ≅ G.map f h ≫ s) :
    first G m X ≫ r ≫ h ≅ G.map (G.map f f) h ≫ last G s ≫ s :=
  post a h (Category.assoc ..).symm (Category.assoc ..).symm ≪≫ whiskerLeftIso _ v ≪≫
    post (acrossLast G v) s (Category.assoc ..).symm (Category.assoc ..).symm

/-- Removing the unit in the source before applying the map. -/
def sourceUnit {Z : B} {j : X ⟶ Z} {t : Z ⟶ X} (l : j ≫ t ≅ 𝟙 X)
    (h : X ⟶ Y) : j ≫ t ≫ h ≅ h :=
  post l h (Category.assoc ..).symm (Category.id_comp _).symm

/-- Move a map through a unit inserted on the left. -/
def acrossLeft (e : i ≫ f ≅ i') (h : X ⟶ Y) :
    insertL G i X ≫ G.map f h ≅ h ≫ insertL G i' Y :=
  pre (eqToHom (G.left_obj X).symm)
    (slot₁ G (e ≪≫ eqToIso (Category.id_comp i').symm) h) (Category.assoc ..) (by
      unfold insertL
      rw [← Category.assoc, G.left_inv, Category.assoc])

/-- Move a map through a unit inserted on the right. -/
def acrossRight (e : i ≫ f ≅ i') (h : X ⟶ Y) :
    insertR G i X ≫ G.map h f ≅ h ≫ insertR G i' Y :=
  pre (eqToHom (G.right_obj X).symm)
    (slot₂ G h (e ≪≫ eqToIso (Category.id_comp i').symm)) (Category.assoc ..) (by
      unfold insertR
      rw [← Category.assoc, G.right_inv, Category.assoc])

/-- Preserve the left unit and remove it in the target. -/
def targetLeft (e : i ≫ f ≅ i') (v : r ≫ h ≅ G.map f h ≫ s) (l : Left G i' s) :
    insertL G i X ≫ r ≫ h ≅ h :=
  whiskerLeftIso _ v ≪≫ post (acrossLeft G e h) s (Category.assoc ..).symm
    (Category.assoc ..).symm ≪≫ pre h l rfl (Category.comp_id h).symm

/-- Preserve the right unit and remove it in the target. -/
def targetRight (e : i ≫ f ≅ i') (u : m ≫ f ≅ G.map f f ≫ m') (l : Right G m' i') :
    insertR G i A ≫ m ≫ f ≅ f :=
  whiskerLeftIso _ u ≪≫ post (acrossRight G e f) m' (Category.assoc ..).symm
    (Category.assoc ..).symm ≪≫ pre f l rfl (Category.comp_id f).symm

end Pasting

namespace Algebra
open Pasting
variable {G} {S : Algebra G A} {T : Algebra G A'}

/-- A strong algebra map `S ⟶ T` with coherent invertible multiplication
and unit comparisons. -/
structure Hom (S : Algebra G A) (T : Algebra G A') where
  /-- Underlying 1-morphism. -/
  hom : A ⟶ A'
  /-- Comparison between mapping the product and multiplying the images. -/
  mul : S.mul ≫ hom ≅ G.map hom hom ≫ T.mul
  /-- Comparison between mapping the unit and the target unit. -/
  one : S.one ≫ hom ≅ T.one
  /-- Compatibility with reassociation. -/
  assoc : sourceAssoc G S.assoc mul = targetAssoc G mul mul T.assoc
  /-- Compatibility with left units. -/
  left : sourceUnit S.left hom = targetLeft G one mul T.left
  /-- Compatibility with right units. -/
  right : sourceUnit S.right hom = targetRight G one mul T.right

/-- An algebra 2-morphism `θ` intertwines both structural comparisons. -/
@[ext] structure Hom₂ (F H : S.Hom T) where
  /-- Underlying 2-cell. -/
  cell : F.hom ⟶ H.hom
  /-- Multiplication square. -/
  mul : S.mul ◁ cell ≫ H.mul.hom = F.mul.hom ≫ G.cell cell cell ▷ T.mul
  /-- Unit triangle. -/
  one : S.one ◁ cell ≫ H.one.hom = F.one.hom

/-- The identity algebra 2-cell has underlying 2-cell `𝟙 F.hom`. -/
def Hom₂.id (F : S.Hom T) : Hom₂ F F where
  cell := 𝟙 F.hom
  mul := by rw [whiskerLeft_id, G.cell_id, id_whiskerRight, Category.comp_id, Category.id_comp]
  one := by rw [whiskerLeft_id, Category.id_comp]

/-- Vertical composition of algebra 2-cells is composition in the ambient
hom category. -/
def Hom₂.comp {F H K : S.Hom T} (u : Hom₂ F H) (v : Hom₂ H K) : Hom₂ F K where
  cell := u.cell ≫ v.cell
  mul := by
    rw [whiskerLeft_comp, G.cell_comp, comp_whiskerRight, Category.assoc, v.mul,
      ← Category.assoc, u.mul, Category.assoc]
  one := by rw [whiskerLeft_comp, Category.assoc, v.one, u.one]

/-- The category of strong algebra maps and compatible 2-cells. -/
instance homCategory : Category (S.Hom T) where
  Hom := Hom₂
  id := Hom₂.id
  comp := Hom₂.comp
  id_comp u := Hom₂.ext (Category.id_comp u.cell)
  comp_id u := Hom₂.ext (Category.comp_id u.cell)
  assoc u v w := Hom₂.ext (Category.assoc u.cell v.cell w.cell)

/-- The underlying 1-morphism and underlying 2-cell of an algebra map. -/
def forgetHom (S : Algebra G A) (T : Algebra G A') : S.Hom T ⥤ (A ⟶ A') where
  obj F := F.hom
  map u := u.cell

instance (S : Algebra G A) (T : Algebra G A') : (forgetHom S T).Faithful where
  map_injective h := Hom₂.ext h

/-- An equivariant map over a strong algebra map `F`. Its comparison
identifies `h(ax)` with `F(a)h(x)`. -/
structure LeftModule.Hom (F : S.Hom T) (M : S.LeftModule X) (N : T.LeftModule Y) where
  /-- Underlying 1-morphism. -/
  hom : X ⟶ Y
  /-- Action comparison. -/
  act : M.act ≫ hom ≅ G.map F.hom hom ≫ N.act
  /-- Compatibility with reassociating two actions. -/
  assoc : sourceAssoc G M.assoc act = targetAssoc G F.mul act N.assoc
  /-- Compatibility with the unit acting. -/
  left : sourceUnit M.left hom = targetLeft G F.one act N.left

/-- A 2-cell over an algebra 2-morphism is compatible with the two action
comparisons. -/
@[ext] structure LeftModule.Hom₂ {F H : S.Hom T} (u : Algebra.Hom₂ F H)
    {M : S.LeftModule X} {N : T.LeftModule Y} (P : M.Hom F N) (Q : M.Hom H N) where
  /-- Underlying 2-cell. -/
  cell : P.hom ⟶ Q.hom
  /-- Action square. -/
  act : M.act ◁ cell ≫ Q.act.hom = P.act.hom ≫ G.cell u.cell cell ▷ N.act

/-- Vertical composition of equivariant 2-cells lies over the vertical
composition of the two algebra 2-cells. -/
def LeftModule.Hom₂.comp {F H K : S.Hom T} {u : Algebra.Hom₂ F H} {v : Algebra.Hom₂ H K}
    {M : S.LeftModule X} {N : T.LeftModule Y} {P : M.Hom F N} {Q : M.Hom H N} {R : M.Hom K N}
    (x : LeftModule.Hom₂ u P Q) (y : LeftModule.Hom₂ v Q R) :
    LeftModule.Hom₂ (u.comp v) P R where
  cell := x.cell ≫ y.cell
  act := by
    change M.act ◁ (x.cell ≫ y.cell) ≫ R.act.hom =
      P.act.hom ≫ G.cell (u.cell ≫ v.cell) (x.cell ≫ y.cell) ▷ N.act
    rw [whiskerLeft_comp, G.cell_comp, comp_whiskerRight, Category.assoc, y.act,
      ← Category.assoc, x.act, Category.assoc]

/-- An algebra map acts on its regular modules. -/
def Hom.regular (F : S.Hom T) : S.regular.Hom F T.regular where
  hom := F.hom
  act := F.mul
  assoc := F.assoc
  left := F.left

/-- The regular-module construction preserves algebra 2-cells. -/
def Hom₂.regular {F H : S.Hom T} (u : Hom₂ F H) :
    LeftModule.Hom₂ u F.regular H.regular where
  cell := u.cell
  act := u.mul

end Algebra
end CatLib.TwoCategory.Gray
