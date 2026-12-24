/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:50:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StrongUnit

/-! # Strong functors on categories of units

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
3.15 and 3.17–3.18. A lift must preserve the given tensorator as well as the
underlying functor. Its unit structures, if they exist, are forced.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.Comparison
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C H : Type*} [Category* C] [Category* H] {A : TensorReassociation C}
  {D : TensorReassociation H} {F G : C ⥤ H} (p : A.Comparison D F)
  {I I' : C} {J : H}

variable [A.Coherent] [D.Coherent]

/-- The constraints on a unit with multiplication (15), tested on the image. -/
theorem image_left (U : A.LR I) (S : D.LR (F.obj I))
    (h : S.toSaavedra.mul = p.imageMul U.toSaavedra) (X : C) :
    (p.μ I X).hom ≫ F.map (U.left.hom.app X) = S.left.hom.app (F.obj X) := by
  have hu : p.SaavedraMap U.toSaavedra S.toSaavedra (Iso.refl _) := by
    unfold SaavedraMap
    rw [h, Iso.refl_hom, D.map_id, Category.id_comp, Category.comp_id]
  have hl := (p.lrMap_of_saavedraMap U S _ hu).left X
  unfold right at hl
  rw [Iso.refl_hom, D.map_id, Category.id_comp] at hl
  exact hl

/-- The image of a unit arrow is a unit arrow, for the induced multiplications. -/
theorem map_compatible {U : A.LR I} {V : A.LR I'} {f : I ⟶ I'} (hf : U.Compatible V f)
    {S : D.LR (F.obj I)} {T : D.LR (F.obj I')}
    (hs : S.toSaavedra.mul = p.imageMul U.toSaavedra)
    (ht : T.toSaavedra.mul = p.imageMul V.toSaavedra) :
    S.Compatible T (F.map f) := by
  have : IsIso f := by rw [(U.compatible_iff_eq_comparison V f).1 hf]; infer_instance
  have hm := ((U.compatible_iff_saavedra V _).1 hf).mul
  apply (S.compatible_iff_saavedra T _).2
  refine ⟨S.toSaavedra.tensorCancellable _, ?_⟩
  rw [hs, ht]
  simp only [imageMul, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, p.natural_assoc,
    ← F.map_comp, hm]

/-- Kock 3.15. Multiplicativity of a transformation implies the unit condition
as soon as its component on the unit is tensor cancellable. -/
theorem unit_of_multiplicative (q : A.Comparison D G) (U : A.LR I) (V : D.LR J)
    {e : J ≅ F.obj I} {d : J ≅ G.obj I} (he : p.LRMap U V e) (hd : q.LRMap U V d)
    (t : F ⟶ G) (ht : ∀ X Y, (p.μ X Y).hom ≫ t.app (A.tensor X Y) =
      D.map (t.app X) (t.app Y) ≫ (q.μ X Y).hom)
    (hc : D.TensorCancellable (t.app I)) : e.hom ≫ t.app I = d.hom := by
  let S := p.imageUnit U.toSaavedra V e
  let T := q.imageUnit U.toSaavedra V d
  have := (tensorCancellable_iff_isIso S.toLR T.toLR _).mp hc
  let i := e ≪≫ asIso (t.app I)
  have hi : q.SaavedraMap U.toSaavedra V.toSaavedra i := by
    have hx := (p.lrMap_iff_saavedraMap U V e).1 he
    unfold SaavedraMap imageMul at hx ⊢
    simp only [i, Iso.trans_hom, asIso_hom, Functor.mapIso_hom] at hx ⊢
    rw [← Category.assoc, hx, Category.assoc, Category.assoc, t.naturality,
      ← Category.assoc (p.μ I I).hom, ht, Category.assoc, ← Category.assoc, D.map_comp]
  exact congrArg Iso.hom ((q.unique_of_image U V T rfl).unique
    (q.lrMap_of_saavedraMap U V i hi) hd)

/-- A lift over `F` and the specified tensorator. The underlying objects,
maps and tensor comparisons are fixed literally by the commutative square. -/
structure Lift where
  obj (U : A.LRUnit) : D.LR (F.obj U.carrier)
  map {U V : A.LRUnit} (f : U ⟶ V) : (obj U).Compatible (obj V) (F.map f.val)
  tensor (U V : A.LRUnit) : ((obj U).tensor (obj V)).Compatible
    (obj ((LRUnit.tensorReassociation A).tensor U V)) (p.μ U.carrier V.carrier).hom

variable {p}

namespace Lift
variable (L : p.Lift)

/-- The lifted functor on units. -/
def functor : A.LRUnit ⥤ D.LRUnit where
  obj U := ⟨_, L.obj U⟩
  map f := ⟨_, L.map f⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The underlying square commutes strictly. -/
theorem forget : L.functor ⋙ LRUnit.forget D = LRUnit.forget A ⋙ F := rfl

/-- The lifted tensorator, with the original tensorator as its underlying map. -/
def comparison : (LRUnit.tensorReassociation A).Comparison (LRUnit.tensorReassociation D)
    L.functor where
  μ U V := asIso (show (LRUnit.tensorReassociation D).tensor (L.functor.obj U) (L.functor.obj V)
      ⟶ L.functor.obj ((LRUnit.tensorReassociation A).tensor U V) from ⟨_, L.tensor U V⟩)
  natural _ _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

theorem comparison_hom (U V : A.LRUnit) :
    (LRUnit.forget D).map (L.comparison.μ U V).hom = (p.μ U.carrier V.carrier).hom := rfl

/-- The multiplication is forced by preservation of the tensorator
and of the left constraint, regarded as a morphism of units. -/
theorem imageMul_eq (U : A.LRUnit) : (L.obj U).toSaavedra.mul = p.imageMul U.unit.toSaavedra := by
  let f : (LRUnit.tensorReassociation A).tensor U U ⟶ U := ⟨_, U.unit.tensor_snd U.unit⟩
  have h := (L.tensor U U).comp (L.map f)
  apply Iso.ext
  exact ((L.obj U).tensor (L.obj U)).existsUnique_compatible (L.obj U) |>.unique
    ((L.obj U).tensor_snd (L.obj U)) h

instance : Subsingleton p.Lift where
  allEq L M := by
    have h : L.obj = M.obj := by
      funext U
      apply (D.unitEquiv _).injective
      exact Saavedra.ext ((L.imageMul_eq U).trans (M.imageMul_eq U).symm)
    cases L
    cases M
    congr

/-- A lift supplies compatibility with any chosen pair of units. -/
theorem compatible (U : A.LR I) (V : D.LR J) :
    p.LRMap U V (V.comparison (L.obj ⟨I, U⟩)) := by
  let S := L.obj ⟨I, U⟩
  have h := (V.compatible_iff_saavedra S _).1
    ((V.compatible_iff_eq_comparison S _).2 rfl)
  apply (p.lrMap_iff_saavedraMap U V _).2
  unfold SaavedraMap
  rw [← L.imageMul_eq ⟨I, U⟩]
  exact h.mul

end Lift

variable (p)

/-- Kock 3.17. Construct the unique lift given any isomorphism from a target
unit to the image of a source unit. Its multiplication need not be specified. -/
def lift (U : A.LR I) (V : D.LR J) (e : J ≅ F.obj I) : p.Lift := by
  let S (W : A.LRUnit) := p.imageUnit W.unit.toSaavedra V (e ≪≫ F.mapIso (U.comparison W.unit))
  have hm (W : A.LRUnit) : (S W).toLR.toSaavedra.mul = p.imageMul W.unit.toSaavedra := by
    rw [Saavedra.toLR_toSaavedra]
    rfl
  refine ⟨fun W => (S W).toLR, fun {W W'} f => p.map_compatible f.property (hm W) (hm W'),
    fun W W' => ?_⟩
  have h := p.map_compatible (W.unit.tensor_snd W'.unit)
    (hm ((LRUnit.tensorReassociation A).tensor W W')) (hm W')
  apply LR.Compatible.of_comp _ h
  rw [p.image_left W.unit _ (hm W)]
  exact (S W).toLR.tensor_snd (S W').toLR

/-- The existence statement of Kock 3.17, with strict agreement on both
underlying arrows and tensorators built into `Lift`. -/
theorem nonempty_lift_iff (U : A.LR I) (V : D.LR J) :
    Nonempty p.Lift ↔ ∃ e : J ≅ F.obj I, p.LRMap U V e :=
  ⟨fun ⟨L⟩ => ⟨_, L.compatible U V⟩, fun ⟨e, _⟩ => ⟨p.lift U V e⟩⟩

variable {K : Type*} [Category* K] {E : TensorReassociation K} [E.Coherent] {R : H ⥤ K}
  {q : D.Comparison E R} {p}

/-- Composing lifts preserves the composite tensorator on the nose. -/
def Lift.comp (L : p.Lift) (M : q.Lift) : (p.comp q).Lift where
  obj U := M.obj (L.functor.obj U)
  map f := M.map (L.functor.map f)
  tensor U V := (M.tensor (L.functor.obj U) (L.functor.obj V)).comp
    (M.map (L.comparison.μ U V).hom)

theorem Lift.comp_functor (L : p.Lift) (M : q.Lift) :
    (L.comp M).functor = L.functor ⋙ M.functor := rfl

end CatLib.TensorReassociation.Comparison
