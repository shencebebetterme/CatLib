/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:58:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GentleFunctor

/-! # A contractible category of unit choices

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
§5. A gentle strong multiplicative functor from a contractible category
factors through the category of all units by a multiplicative equivalence.
The factorization is strict on underlying functors and tensorators.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C H : Type*} [Category* C] [Category* H] [∀ i j : H, Unique (i ⟶ j)]
  {A : TensorReassociation C} {B : TensorReassociation H} {F : H ⥤ C}

/-- All endofunctors of a codiscrete category are fully faithful. -/
def codiscreteFullyFaithful (G : H ⥤ H) : G.FullyFaithful where
  preimage _ := default
  map_preimage _ := Subsingleton.elim _ _
  preimage_map _ := Subsingleton.elim _ _

/-- Every object of a codiscrete category is a unit for any multiplication. -/
def codiscreteUnit (B : TensorReassociation H) (i : H) : B.Saavedra i where
  mul := uniqueIso _ _
  left := codiscreteFullyFaithful _
  right := codiscreteFullyFaithful _

namespace Comparison
variable (p : B.Comparison A F) (h : A.Gentle F)

/-- The unit indexed by `i`. Its multiplication is the tensorator followed
by the image of the unique contraction in the indexing category. -/
def fairUnit (i : H) : A.Saavedra (F.obj i) where
  mul := p.imageMul (B.codiscreteUnit i)
  left := (h.cancellable i).1.some
  right := (h.cancellable i).2.some

variable [A.Coherent] [B.Coherent]

theorem fairUnit_mul (i : H) :
    (p.fairUnit h i).toLR.toSaavedra.mul =
      p.imageMul (B.codiscreteUnit i).toLR.toSaavedra := by
  rw [Saavedra.toLR_toSaavedra, Saavedra.toLR_toSaavedra]
  rfl

/-- The functor to all units over the original gentle functor. -/
def fairFunctor : H ⥤ A.LRUnit where
  obj i := ⟨F.obj i, (p.fairUnit h i).toLR⟩
  map {i j} f := ⟨F.map f, p.map_compatible (U := (B.codiscreteUnit i).toLR)
    (V := (B.codiscreteUnit j).toLR) ⟨fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩ (p.fairUnit_mul h i) (p.fairUnit_mul h j)⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

theorem fairFunctor_forget : p.fairFunctor h ⋙ LRUnit.forget A = F := rfl

/-- The tensorator of the original gentle functor is compatible with these units. -/
theorem fairFunctor_tensor (i j : H) :
    ((p.fairUnit h i).toLR.tensor (p.fairUnit h j).toLR).Compatible
      (p.fairUnit h (B.tensor i j)).toLR (p.μ i j).hom := by
  have hh := ((p.fairFunctor h).map ((B.codiscreteUnit i).toLR.left.hom.app j)).property
  apply LR.Compatible.of_comp _ hh
  change ((p.fairUnit h i).toLR.tensor _).Compatible _
    ((p.μ i j).hom ≫ F.map ((B.codiscreteUnit i).toLR.left.hom.app j))
  rw [p.image_left _ _ (p.fairUnit_mul h i)]
  exact (p.fairUnit h i).toLR.tensor_snd _

/-- Lifted strong multiplicative structure. -/
def fairComparison : B.Comparison (LRUnit.tensorReassociation A) (p.fairFunctor h) where
  μ i j := asIso (show (LRUnit.tensorReassociation A).tensor ((p.fairFunctor h).obj i)
      ((p.fairFunctor h).obj j) ⟶ (p.fairFunctor h).obj (B.tensor i j) from
    ⟨_, p.fairFunctor_tensor h i j⟩)
  natural _ _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

theorem fairComparison_forget (i j : H) :
    (LRUnit.forget A).map ((p.fairComparison h).μ i j).hom = (p.μ i j).hom := rfl

/-- Kock 5.5, comparison of a fair presentation with the canonical one.
The equivalence has the same underlying diagram and tensor comparison.
The inverse depends on the choice of a point of the contractible category. -/
def fairEquivalence (i : H) : H ≌ A.LRUnit where
  functor := p.fairFunctor h
  inverse := (Functor.const _).obj i
  unitIso := NatIso.ofComponents (fun _ => uniqueIso _ _) (fun _ => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun _ => uniqueIso _ _) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

omit [B.Coherent] in
/-- A multiplicative square between fair presentations gives a unit
comparison for *any* two chosen points, by applying its natural isomorphism
after the unique change of point. This includes strict squares. -/
theorem fair_square {C' H' : Type*} [Category* C'] [Category* H']
    [∀ i j : H', Unique (i ⟶ j)] {D : TensorReassociation C'} [D.Coherent]
    {E : TensorReassociation H'} [E.Coherent] {F' : H' ⥤ C'} (q : E.Comparison D F')
    (k : D.Gentle F') {R : H ⥤ H'} {G : C ⥤ C'} (r : B.Comparison E R)
    (g : A.Comparison D G) (e : R ⋙ F' ≅ F ⋙ G)
    (he : ∀ i j, ((r.comp q).μ i j).hom ≫ e.hom.app (B.tensor i j) =
      D.map (e.hom.app i) (e.hom.app j) ≫ ((p.comp g).μ i j).hom)
    (i : H) (j : H') :
    g.LRMap (p.fairUnit h i).toLR (q.fairUnit k j).toLR
      (F'.mapIso (uniqueIso j (R.obj i)) ≪≫ e.app i) := by
  rw [lrMap_iff_saavedraMap, Saavedra.toLR_toSaavedra, Saavedra.toLR_toSaavedra]
  have hm := ((q.fairFunctor k).map (uniqueIso j (R.obj i)).hom).property
  change (q.fairUnit k j).toLR.Compatible (q.fairUnit k (R.obj i)).toLR
    (F'.map (uniqueIso j (R.obj i)).hom) at hm
  rw [LR.compatible_iff_saavedra, Saavedra.toLR_toSaavedra, Saavedra.toLR_toSaavedra] at hm
  have hx : (q.fairUnit k (R.obj i)).mul.hom ≫ e.hom.app i =
      D.map (e.hom.app i) (e.hom.app i) ≫ (g.imageMul (p.fairUnit h i)).hom := by
    let u := (B.codiscreteUnit i).mul.hom
    have hu : (E.codiscreteUnit (R.obj i)).mul.hom = (r.μ i i).hom ≫ R.map u :=
      Subsingleton.elim _ _
    have hz := congrArg (· ≫ G.map (F.map u)) (he i i)
    simp only [comp, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at hz
    simp only [fairUnit, imageMul, Iso.trans_hom, Functor.mapIso_hom, hu,
      F'.map_comp, G.map_comp, Category.assoc]
    have hn : F'.map (R.map u) ≫ e.hom.app i =
        e.hom.app (B.tensor i i) ≫ G.map (F.map u) := e.hom.naturality u
    rw [hn]
    exact hz
  unfold SaavedraMap
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, ← Category.assoc, hm.mul,
    Category.assoc, hx, ← Category.assoc, D.map_comp]

end Comparison

end CatLib.TensorReassociation
