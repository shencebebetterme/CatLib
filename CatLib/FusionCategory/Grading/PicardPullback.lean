/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:10:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardRestriction
public import CatLib.FusionCategory.Grading.ProductComparison
public import CatLib.GroupTheory.FourCocyclePullback

/-! # Restricting a Brauer–Picard multiplication to another group

A group homomorphism reindexes the factors of a homogeneous multiplication.
For the comparison of the pentagons, the map of orthogonal sums need only
be faithful. In particular the homomorphism need not be injective.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication
open CategoryTheory MonoidalCategory Limits
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

universe u
variable {k H G : Type u} [Field k] [Group H] [Group G] {B : Type (u+1)} [Category.{u} B]
    [FusionCategory k B] (P : PicardMultiplication k G B) (f : H →* G)

/-- The pulled back pieces have the original product functors with
their output degrees reindexed by multiplicativity. -/
def comap : PicardMultiplication k H B where
  piece i := P.piece (f i)
  one := by rw [map_one,P.one]
  product i j := P.productTo (map_mul f i j).symm

local notation "Q" => P.comap f

theorem comap_productTo {i j l : H} (e : i*j = l) :
    (Q).productTo e = P.productTo ((map_mul f i j).symm.trans (congrArg f e)) := by
  subst l
  rfl

/-- Forget the new tags of the homogeneous objects. -/
abbrev comapFunctor : (Q).Homogeneous ⥤ P.Homogeneous :=
  OrthogonalSum.fold (D := fun g => ((Q).piece g).carrier) fun g => P.tag (f g)

local notation "J" => P.comapFunctor f

theorem comapFunctor_map {g : H} {x y : ((Q).piece g).carrier} (r : x ⟶ y) :
    (J).map (((Q).tag g).map r) = (P.tag (f g)).map r :=
  OrthogonalSum.fold_map (D := fun g => ((Q).piece g).carrier) (fun i => P.tag (f i)) r

/-- Comparison for each pair of degrees. -/
def comapTensor (X Y : (Q).Homogeneous) :
    P.products.obj ((J).obj X) ((J).obj Y) ≅ (J).obj ((Q).products.obj X Y) :=
  (P.tagProductIso (map_mul f X.degree Y.degree).symm).app (X.obj,Y.obj)

local notation "t" => P.comapTensor f
variable (a : P.Reassociation)
local notation "T" => OrthogonalSum.Products.Comparisons.reassociation (P.comparisons a)

theorem comapTensor_natural (u₁ : P.Reassociation) (u₂ : (Q).Reassociation) {X X' Y Y' : (Q).Homogeneous} (v : X ⟶ X') (r : Y ⟶ Y') :
    ((P.comparisons u₁).reassociation).map ((J).map v) ((J).map r) ≫ ((t) X' Y').hom =
      ((t) X Y).hom ≫ (J).map ((((Q).comparisons u₂).reassociation).map v r) := by
  induction v using OrthogonalSum.hom_induction with
  | zero => rw [((Q).homogeneousGrading u₂).map_zero_left, Functor.map_zero, Functor.map_zero,
      (P.homogeneousGrading u₁).map_zero_left, zero_comp, comp_zero]
  | @single g x x' v =>
    induction r using OrthogonalSum.hom_induction with
    | zero => rw [((Q).homogeneousGrading u₂).map_zero_right, Functor.map_zero, Functor.map_zero,
        (P.homogeneousGrading u₁).map_zero_right, zero_comp, comp_zero]
    | @single h y y' r =>
      erw [(Q).presentation_map u₂ v r, P.comapFunctor_map f v,
        P.comapFunctor_map f r, P.comapFunctor_map f, P.presentation_map u₁ (g := f g) (h := f h) v r]
      exact (P.tagProductIso (map_mul f g h).symm).hom.naturality (v ×ₘ r)

/-- Keep the pairing and the map from the original tensor in a single
dependent pair when transporting the target. -/
def comapPair {i j l : H} (e : i*j = l) :
    Σ L : BimoduleTensorProduct.{u,u+1} k B B B
      (P.piece (f i)).carrier (P.piece (f j)).carrier (P.piece (f l)).carrier,
      ∀ (X : (P.piece (f i)).carrier) (Y : (P.piece (f j)).carrier),
        (P.products.functor (f i) (f j)).obj (X,Y) ⟶
          (P.tag (f l)).obj (L.tensor.obj.toFunctor.obj (X,Y)) :=
  ⟨(Q).productTo e, fun X Y =>
    ((t) (((Q).tag i).obj X) (((Q).tag j).obj Y)).hom ≫
      (J).map (((Q).tagProductIso e).hom.app (X,Y))⟩

theorem comapPair_eq {i j l : H} (e : i*j = l) :
    P.comapPair f e =
      ⟨P.productTo ((map_mul f i j).symm.trans (congrArg f e)),
        fun X Y => (P.tagProductIso ((map_mul f i j).symm.trans (congrArg f e))).hom.app (X,Y)⟩ := by
  subst l
  refine congrArg (Sigma.mk _) ?_
  funext X Y
  change _ ≫ (J).map (𝟙 _) = _
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

variable {P a} (h : P.CompatibleReassociation a)

include h in
private theorem comap_triple {i j l z : H} (e : i*j*l = z) (d : i*(j*l) = z) :
    ∃ c : ((Q).product i j).tensor.obj.tripleLeft (P.comapPair f e).1.tensor.obj ≅
        ((Q).product j l).tensor.obj.tripleRight (P.comapPair f d).1.tensor.obj,
      BalancedBifunctor.IsReassociation ((Q).product i j).outer (P.comapPair f e).1.outer
        ((Q).product j l).outer (P.comapPair f d).1.outer c ∧
      ∀ (X : ((Q).piece i).carrier) (Y : ((Q).piece j).carrier) (Z : ((Q).piece l).carrier),
        (T).right ((P.tagProductIso (map_mul f i j).symm).hom.app (X,Y)) ((P.tag (f l)).obj Z) ≫
          (P.comapPair f e).2 (((Q).product i j).tensor.obj.toFunctor.obj (X,Y)) Z ≫
          (P.tag (f z)).map (c.hom.app (X,Y,Z)) =
        (T).α ((P.tag (f i)).obj X) ((P.tag (f j)).obj Y) ((P.tag (f l)).obj Z) ≫
          (T).left ((P.tag (f i)).obj X) ((P.tagProductIso (map_mul f j l).symm).hom.app (Y,Z)) ≫
          (P.comapPair f d).2 X (((Q).product j l).tensor.obj.toFunctor.obj (Y,Z)) := by
  rw [comapPair_eq, comapPair_eq]
  obtain ⟨c,s,r⟩ := h.reindex (map_mul f i j).symm (map_mul f j l).symm
    ((map_mul f (i*j) l).symm.trans (congrArg f e))
    ((map_mul f i (j*l)).symm.trans (congrArg f d))
  refine ⟨c,s,?_⟩
  intro X Y Z
  exact r X Y Z

include h in
/-- Restriction simultaneously transports balanced reassociations
and compares the tensor products on the two orthogonal sums. -/
theorem CompatibleReassociation.exists_comap :
    ∃ c : (Q).Reassociation, (Q).CompatibleReassociation c ∧
      Nonempty (((Q).comparisons c).reassociation.Comparison (T) (J)) := by
  choose c hc hs using fun i j l => comap_triple f h (mul_assoc i j l) rfl
  refine ⟨c,hc,⟨⟨t,comapTensor_natural P f a c,?_⟩⟩⟩
  rintro ⟨i,X⟩ ⟨j,Y⟩ ⟨l,Z⟩
  have r := hs i j l X Y Z
  simp only [comapPair,Category.assoc] at r
  erw [(J).map_id,Category.comp_id] at r
  erw [(Q).tag_reassociate c X Y Z, (J).map_comp, P.comapFunctor_map f]
  exact r

/-- The pentagon class is natural for every homomorphism of grading groups. -/
theorem obstruction₄_comap (p : P.HasReassociation) (q : (Q).HasReassociation) :
    (Q).obstruction₄ q = scalarPullback kˣ f 4 (P.obstruction₄ p) := by
  have ha := p.choose_spec
  obtain ⟨c,hc,⟨r⟩⟩ := ha.exists_comap f
  have e : hc.defect = fun i j l m => ha.defect (f i) (f j) (f l) (f m) := by
    apply hc.hasDefect.unique
    intro W X Y Z
    apply r.scalar_pentagon W X Y Z
    exact ha.hasDefect.eq ((J).obj W) ((J).obj X) ((J).obj Y) ((J).obj Z)
  rw [obstruction₄_eq q hc, obstruction₄_eq p ha]
  unfold TensorReassociation.GradedStructure.HasDefect.obstruction₄
  rw [ha.hasDefect.cocycle.pullback_class]
  congr 1

end CatLib.PicardMultiplication
