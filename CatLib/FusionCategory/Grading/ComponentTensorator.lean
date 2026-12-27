/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:46:18 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ProductEquivalence
public import CatLib.CategoryTheory.Linear.OrthogonalRestriction

/-!
# Recovering the component tensorators

Restrict the oplax tensorator of a monoidal functor between homogeneous
systems to the original pairings. Reflection of associativity uses the
canonical relabelling of the left parenthesization.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] {A B : Type (u+1)} [Category.{u} A] [Category.{u} B]
    [FusionCategory k A] [FusionCategory k B]
    {P : PicardMultiplication k G A} {Q : PicardMultiplication k G B}

namespace ProductMap
variable (j : P.ProductMap Q) (a : P.Reassociation) (b : Q.Reassociation)
local notation "S" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons a)
local notation "T" => OrthogonalSum.Products.Comparisons.reassociation (Q.comparisons b)

theorem intertwines_of_compat (w : ∀ X Y Z : P.Homogeneous,
    j.total.map ((S).α X Y Z) ≫ (j.tensorator X ((S).tensor Y Z)).hom ≫
      (T).left (j.total.obj X) (j.tensorator Y Z).hom =
    (j.tensorator ((S).tensor X Y) Z).hom ≫
      (T).right (j.tensorator X Y).hom (j.total.obj Z) ≫
        (T).α (j.total.obj X) (j.total.obj Y) (j.total.obj Z)) :
    j.Intertwines a b := by
  intro g h l x y z
  let p := mul_assoc g h l
  let r := (P.product g h).tensor.obj.toFunctor.obj (x,y)
  have q := w ((P.tag g).obj x) ((P.tag h).obj y) ((P.tag l).obj z)
  erw [P.tag_reassociate a x y z, j.total.map_comp, j.total_map,
    Q.tag_reassociate b ((j.F g).obj x) ((j.F h).obj y) ((j.F l).obj z),
    Q.tag_right_relabel_assoc b p (j.app g h x y).hom ((j.F l).obj z),
    j.tensorator_relabel_assoc p r z, Q.tag_left b ((j.F g).obj x) (j.app h l y z).hom,
    Category.assoc] at q
  apply (Q.tag (g*(h*l))).map_injective
  simp only [Functor.map_comp]
  exact (cancel_epi _).mp q

end ProductMap

variable [IsAlgClosed k] (a : P.CoherentReassociation) (b : Q.CoherentReassociation)
    (F : ∀ g : G, (P.piece g).carrier ⥤ (Q.piece g).carrier)
    [∀ g, (F g).Additive]

abbrev foldPieces : a.pieces ⥤ b.pieces :=
  OrthogonalSum.fold (D := fun g => (P.piece g).carrier) fun g => F g ⋙ Q.tag g

local notation "L" => foldPieces a b F

theorem foldPieces_map {g : G} {x y : (P.piece g).carrier} (f : x ⟶ y) :
    (L).map ((P.tag g).map f) = (Q.tag g).map ((F g).map f) :=
  OrthogonalSum.fold_map (D := fun g => (P.piece g).carrier) (fun i => F i ⋙ Q.tag i) f

variable [(foldPieces a b F).Monoidal]

def componentIso (g h : G) (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    (F (g*h)).obj ((P.product g h).tensor.obj.toFunctor.obj (x,y)) ≅
      (Q.product g h).tensor.obj.toFunctor.obj ((F g).obj x,(F h).obj y) :=
  (OrthogonalSum.fullyFaithful (fun i => (Q.piece i).carrier) (g*h)).preimageIso
    (Functor.Monoidal.μIso (L) ((P.tag g).obj x) ((P.tag h).obj y)).symm

theorem componentIso_map (g h : G) (x : (P.piece g).carrier) (y : (P.piece h).carrier) :
    (Q.tag (g*h)).map (componentIso a b F g h x y).hom =
      δ (L) ((P.tag g).obj x) ((P.tag h).obj y) := by
  unfold componentIso tag
  rw [Functor.FullyFaithful.preimageIso_hom,Functor.FullyFaithful.map_preimage]
  rfl

variable [∀ g, (F g).Linear k] [∀ g, (F g).IsEquivalence]

def collect : P.ProductMap Q where
  F := F
  i g h := NatIso.ofComponents (fun p => componentIso a b F g h p.1 p.2) (by
    rintro ⟨x,y⟩ ⟨z,t⟩ ⟨f,r⟩
    apply (Q.tag (g*h)).map_injective
    rw [Functor.map_comp,Functor.map_comp,componentIso_map,componentIso_map]
    have w := (δ_natural (L) ((P.tag g).map f) ((P.tag h).map r)).symm
    change (L).map ((P.comparisons a.val).reassociation.map ((P.tag g).map f) ((P.tag h).map r)) ≫
      δ (L) ((P.tag g).obj z) ((P.tag h).obj t) =
      δ (L) ((P.tag g).obj x) ((P.tag h).obj y) ≫ (Q.comparisons b.val).reassociation.map
        ((L).map ((P.tag g).map f)) ((L).map ((P.tag h).map r)) at w
    erw [P.presentation_map a.val f r,foldPieces_map,foldPieces_map a b F f,foldPieces_map a b F r,
      Q.presentation_map b.val ((F g).map f) ((F h).map r)] at w
    exact w)

theorem collect_tensorator (X Y : P.Homogeneous) :
    ((collect a b F).tensorator X Y).hom = δ (L) X Y :=
  componentIso_map a b F X.degree Y.degree X.obj Y.obj

theorem collect_intertwines : (collect a b F).Intertwines a.val b.val := by
  apply ProductMap.intertwines_of_compat
  intro X Y Z
  let j := collect a b F
  let R := (P.comparisons a.val).reassociation
  let D := (Q.comparisons b.val).reassociation
  rw [collect_tensorator,collect_tensorator,collect_tensorator,collect_tensorator]
  have w := (oplax_associativity (L) X Y Z).symm
  change (L).map ((1 : kˣ) • (1 : kˣ) • R.α X Y Z) ≫ δ (L) X (R.tensor Y Z) ≫
      D.left (j.total.obj X) (δ (L) Y Z) =
    δ (L) (R.tensor X Y) Z ≫ D.right (δ (L) X Y) (j.total.obj Z) ≫
      ((1 : kˣ) • (1 : kˣ) • D.α (j.total.obj X) (j.total.obj Y) (j.total.obj Z)) at w
  rw [one_smul,one_smul,one_smul,one_smul] at w
  exact w

end CatLib.PicardMultiplication
