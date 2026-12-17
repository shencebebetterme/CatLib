/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:12:20 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Map

/-! # Internal bimodules in a Gray monoid

Décoppet, *Rigid and Separable Algebras in Fusion 2-Categories*,
Definition 1.3.4 (https://arxiv.org/abs/2205.06453). A bimodule
has a left and a right action with an invertible comparison. The
mixed pentagons on `AAXD` and `AXDD` use the Gray interchanger.

The heterogeneous pentagon below allows all intermediate objects
to differ. Its specialized paths on four identical inputs agree
definitionally with the algebra paths, so the regular bimodule
uses exactly the original algebra pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Mixed
variable (G : MonoidStructure B)
    {X Y Z W XY YZ ZW XYZ YZW K : B}

/-- Contract the last pair of a left-parenthesized triple. -/
abbrev last (X : B) (q : G.obj Y Z ⟶ YZ) := G.α X Y Z ≫ G.L X q

/-- A reassociation on three possibly different inputs. -/
abbrev Assoc (p : G.obj X Y ⟶ XY) (q : G.obj Y Z ⟶ YZ)
    (s : G.obj XY Z ⟶ XYZ) (t : G.obj X YZ ⟶ XYZ) :=
  G.R p Z ≫ s ≅ last G X q ≫ t

variable (p : G.obj X Y ⟶ XY) (q : G.obj Y Z ⟶ YZ) (r : G.obj Z W ⟶ ZW)
    (s : G.obj XY Z ⟶ XYZ) (t : G.obj X YZ ⟶ XYZ)
    (u : G.obj YZ W ⟶ YZW) (v : G.obj Y ZW ⟶ YZW)
    (w : G.obj XYZ W ⟶ K) (h : G.obj XY ZW ⟶ K) (k : G.obj X YZW ⟶ K)

/-- Apply the given associator on slots one to three. -/
def outer (a : Assoc G p q s t) (W : B) :
    G.R (G.R p Z) W ≫ G.R s W ≅ G.R (last G X q) W ≫ G.R t W :=
  eqToIso (G.R_comp (G.R p Z) s W).symm ≪≫
    (G.tensoringRight W).map₂Iso a ≪≫ eqToIso (G.R_comp (last G X q) t W)

/-- Common strict rebracketing before operating on slots two to four. -/
abbrev shift (X Y Z W : B) :=
  G.R (G.α X Y Z) W ≫ G.α X (G.obj Y Z) W

theorem middle_last (X : B) :
    G.R (last G X q) W ≫ last G X u = shift G X Y Z W ≫ G.L X (G.R q W ≫ u) := by
  unfold last shift
  rw [G.R_comp, G.L_comp, Category.assoc, Category.assoc, ← Category.assoc (G.R (G.L X q) W),
    G.RL, Category.assoc]

theorem final_last (X : B) :
    last G (G.obj X Y) r ≫ last G X v = shift G X Y Z W ≫ G.L X (last G Y r ≫ v) := by
  unfold last shift
  rw [Category.assoc, ← Category.assoc (G.L _ _), G.LL, G.L_comp, G.L_comp]
  simp only [MonoidStructure.α, G.R_eq, G.L_eq, Category.assoc, eqToHom_trans_assoc]

/-- Apply the given associator on slots two to four. -/
def inner (a : Assoc G q r u v) (X : B) :
    G.R (last G X q) W ≫ last G X u ≅ last G (G.obj X Y) r ≫ last G X v :=
  pre (shift G X Y Z W) ((G.tensoringLeft X).map₂Iso a)
    (middle_last G q u X) (final_last G r v X)

/-- Exchange the independent first and last contractions. -/
def disjoint :
    G.R (G.R p Z) W ≫ last G XY r ≅ last G (G.obj X Y) r ≫ G.R p ZW :=
  pre (G.α (G.obj X Y) Z W) (G.interchanger p r) (by
    unfold last
    rw [← Category.assoc, G.RR, Category.assoc]) (Category.assoc ..)

/-- The three-step path `((xy)z)w → (x(yz))w → x((yz)w) → x(y(zw))`. -/
def long (a : Assoc G p q s t) (b : Assoc G t u w k) (c : Assoc G q r u v) :
    G.R (G.R p Z) W ≫ G.R s W ≫ w ≅ last G (G.obj X Y) r ≫ last G X v ≫ k :=
  post (outer G p q s t a W) w (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso (G.R (last G X q) W) b ≪≫
    post (inner G q r u v c X) k (Category.assoc ..).symm (Category.assoc ..).symm

/-- The path through `(xy)(zw)` with disjoint interchange. -/
def short (d : Assoc G s r w h) (e : Assoc G p v h k) :
    G.R (G.R p Z) W ≫ G.R s W ≫ w ≅ last G (G.obj X Y) r ≫ last G X v ≫ k :=
  whiskerLeftIso (G.R (G.R p Z) W) d ≪≫
    post (disjoint G p r) h (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso (last G (G.obj X Y) r) e

/-- The pentagon over any four compatible inputs. -/
def Pentagon (a : Assoc G p q s t) (b : Assoc G t u w k) (c : Assoc G q r u v)
    (d : Assoc G s r w h) (e : Assoc G p v h k) : Prop :=
  long G p q r s t u v w k a b c = short G p r s v w h k d e

end Mixed

namespace Algebra
variable {A D X : B} (S : Algebra G A) (T : Algebra G D)

/-- A left `S` and right `T` bimodule with a coherent invertible
comparison `(ax)d ≅ a(xd)`. -/
structure Bimodule (X : B) where
  /-- The left action, with its own unit and associator. -/
  left : S.LeftModule X
  /-- The right action, with its own unit and associator. -/
  right : T.RightModule X
  /-- Commuting the two actions. -/
  mixed : Mixed.Assoc G left.act right.act right.act left.act
  /-- Apply two left actions and one right action, on `AAXD`. -/
  leftPentagon : Mixed.Pentagon G S.mul left.act right.act left.act left.act
    right.act left.act right.act left.act left.act left.assoc mixed mixed mixed left.assoc
  /-- Apply one left action and two right actions, on `AXDD`. -/
  rightPentagon : Mixed.Pentagon G left.act right.act T.mul right.act left.act
    right.act right.act right.act right.act left.act mixed mixed right.assoc right.assoc mixed

/-- The regular bimodule of any algebra, with multiplication for both
actions and its associator as the comparison. -/
def regularBimodule : S.Bimodule S A where
  left := S.regular
  right := S.regularRight
  mixed := S.assoc
  leftPentagon := S.pentagon
  rightPentagon := S.pentagon

namespace Bimodule
variable {S T} {Y : B} (M : S.Bimodule T X) (N : S.Bimodule T Y)
    {f : X ⟶ Y}
    (l : M.left.act ≫ f ≅ G.L A f ≫ N.left.act)
    (r : M.right.act ≫ f ≅ G.R f D ≫ N.right.act)

/-- Move the map through the right action in the last two slots. -/
def across :
    Mixed.last G A M.right.act ≫ G.L A f ≅ G.R (G.L A f) D ≫ Mixed.last G A N.right.act :=
  pre (G.α A X D) (Pasting.slot₂ G (𝟙 A) r) (Category.assoc ..) (by
    unfold Mixed.last
    rw [← Category.assoc, G.RL, Category.assoc])

/-- Commute the actions in the source and move the map through both. -/
def source :
    G.R M.left.act D ≫ M.right.act ≫ f ≅ G.R (G.L A f) D ≫ Mixed.last G A N.right.act ≫ N.left.act :=
  post M.mixed f (Category.assoc ..).symm (Category.assoc ..).symm ≪≫
    whiskerLeftIso _ l ≪≫ post (across M N r) N.left.act
      (Category.assoc ..).symm (Category.assoc ..).symm

/-- Move the map through both actions and commute them in the target. -/
def target :
    G.R M.left.act D ≫ M.right.act ≫ f ≅ G.R (G.L A f) D ≫ Mixed.last G A N.right.act ≫ N.left.act :=
  whiskerLeftIso _ r ≪≫ post (Pasting.slot₁ G l (𝟙 D)) N.right.act
    (Category.assoc ..).symm (Category.assoc ..).symm ≪≫ whiskerLeftIso _ N.mixed

/-- A strong bimodule map, Décoppet Definition 1.3.5.
Both structural comparisons have the same underlying 1-cell. -/
structure Map where
  /-- Underlying right module map. -/
  right : M.right.Map N.right
  /-- Compatibility with the left action. -/
  act : M.left.act ≫ right.hom ≅ G.L A right.hom ≫ N.left.act
  /-- Reassociation for the left action. -/
  assoc : Pasting.sourceAssoc G M.left.assoc act =
    Pasting.targetAssoc G S.id.mul act N.left.assoc
  /-- Unit law for the left action. -/
  unit : Pasting.sourceUnit M.left.left right.hom = Pasting.targetLeft G S.id.one act N.left.left
  /-- Mixed equation (16). -/
  compat : source M N act right.act = target M N act right.act

variable {M N}

/-- Forgetting the right action gives a left module map. -/
def Map.left (F : M.Map N) : M.left.Map N.left where
  hom := F.right.hom
  act := F.act
  assoc := F.assoc
  left := F.unit

/-- The identity bimodule map commutes with an arbitrary mixed associator. -/
def id (M : S.Bimodule T X) : M.Map M where
  right := M.right.id
  act := M.left.id.act
  assoc := M.left.id.assoc
  unit := M.left.id.left
  compat := by
    have hl : IsIdentity M.left.id.act := .transport _
    have hr : IsIdentity M.right.id.act := .transport _
    have w : IsIdentity (across M M M.right.id.act) := (IsIdentity.slot₂_id G hr A).precompose
    have lhs : HEq (source M M M.left.id.act M.right.id.act) M.mixed :=
      (((hl.left _).trans w.postcompose).dropLast _).trans (IsIdentity.post_id _)
    have rhs : HEq (target M M M.left.id.act M.right.id.act) M.mixed :=
      ((hr.left _).dropFirst _).trans (((IsIdentity.slot₁_id G hl D).postcompose.dropFirst _).trans
        (IsIdentity.left_id _ _ (by
          change G.R (G.L A (𝟙 X)) D = _
          rw [MonoidStructure.R, MonoidStructure.L, G.map_id_id, G.map_id_id])))
    exact eq_of_heq (lhs.trans rhs.symm)

/-- Décoppet Definition 1.3.6. A 2-cell intertwines both action comparisons. -/
@[ext] structure Cell (F H : M.Map N) where
  /-- The right module transformation. -/
  right : F.right ⟶ H.right
  /-- The same underlying cell also commutes with the left action. -/
  comm : M.left.act ◁ right.cell ≫ H.act.hom =
    F.act.hom ≫ (G.tensoringLeft A).map₂ right.cell ▷ N.left.act

/-- The identity 2-cell is the identity on the same underlying right module map. -/
def Cell.id (F : M.Map N) : Cell F F where
  right := 𝟙 F.right
  comm := by
    change M.left.act ◁ 𝟙 F.right.hom ≫ F.act.hom =
      F.act.hom ≫ (G.tensoringLeft A).map₂ (𝟙 F.right.hom) ▷ N.left.act
    rw [whiskerLeft_id, (G.tensoringLeft A).map₂_id, id_whiskerRight, Category.id_comp]
    exact (Category.comp_id F.act.hom).symm

/-- Vertical composition of bimodule 2-cells. -/
def Cell.comp {F H K : M.Map N} (a : Cell F H) (b : Cell H K) : Cell F K where
  right := a.right ≫ b.right
  comm := by
    change M.left.act ◁ (a.right.cell ≫ b.right.cell) ≫ K.act.hom =
      F.act.hom ≫ (G.tensoringLeft A).map₂ (a.right.cell ≫ b.right.cell) ▷ N.left.act
    rw [whiskerLeft_comp, (G.tensoringLeft A).map₂_comp, comp_whiskerRight, Category.assoc,
      b.comm, ← Category.assoc, a.comm, Category.assoc]

/-- The category of strong maps between two internal bimodules. -/
instance mapCategory : Category (M.Map N) where
  Hom := Cell
  id := Cell.id
  comp := Cell.comp
  id_comp a := Cell.ext (Category.id_comp a.right)
  comp_id a := Cell.ext (Category.comp_id a.right)
  assoc a b c := Cell.ext (Category.assoc a.right b.right c.right)

/-- Forget the left action comparison on hom categories. -/
def forget (M : S.Bimodule T X) (N : S.Bimodule T Y) : M.Map N ⥤ M.right.Map N.right where
  obj F := F.right
  map a := a.right

instance : (forget M N).Faithful where
  map_injective h := Cell.ext h

end Bimodule

end Algebra
end CatLib.TwoCategory.Gray
