/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:49:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LaxUnit
public import CatLib.CategoryTheory.Monoidal.UnitTensor

/-! # Unit compatibility of a strong multiplicative functor

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
3.5–3.12. The tensor structures do not require units until the two choices
to be compared are specified.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation.Comparison
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C H : Type*} [Category* C] [Category* H] {A : TensorReassociation C}
  {D : TensorReassociation H} {F : C ⥤ H} (p : A.Comparison D F)
  {I : C} {J : H}

/-- Multiplication (15) of Kock on the image of a unit. -/
def imageMul (S : A.Saavedra I) : D.tensor (F.obj I) (F.obj I) ≅ F.obj I :=
  p.μ I I ≪≫ F.mapIso S.mul

/-- The semigroup isomorphism condition (16). -/
def SaavedraMap (S : A.Saavedra I) (T : D.Saavedra J) (e : J ≅ F.obj I) : Prop :=
  T.mul.hom ≫ e.hom = D.map e.hom e.hom ≫ (p.imageMul S).hom

/-- The two constraint equations (14). -/
structure LRMap (U : A.LR I) (V : D.LR J) (e : J ≅ F.obj I) : Prop where
  left (X : C) : D.right e.hom (F.obj X) ≫ (p.μ I X).hom ≫ F.map (U.left.hom.app X) =
    V.left.hom.app (F.obj X)
  right (X : C) : D.left (F.obj X) e.hom ≫ (p.μ X I).hom ≫ F.map (U.right.hom.app X) =
    V.right.hom.app (F.obj X)

variable (U : A.LR I) (V : D.LR J) (e : J ≅ F.obj I)

/-- Kock 3.10. Even the single left equation at the unit suffices. -/
theorem saavedraMap_of_left
    (h : D.right e.hom (F.obj I) ≫ (p.μ I I).hom ≫ F.map (U.left.hom.app I) =
      V.left.hom.app (F.obj I)) : p.SaavedraMap U.toSaavedra V.toSaavedra e := by
  change V.left.hom.app J ≫ e.hom =
    D.map e.hom e.hom ≫ (p.μ I I).hom ≫ F.map (U.left.hom.app I)
  rw [map_left_right, Category.assoc, h]
  exact (V.left.hom.naturality e.hom).symm

variable [A.Coherent] [D.Coherent]

/-- The corresponding test using only the right equation. -/
theorem saavedraMap_of_right
    (h : D.left (F.obj I) e.hom ≫ (p.μ I I).hom ≫ F.map (U.right.hom.app I) =
      V.right.hom.app (F.obj I)) : p.SaavedraMap U.toSaavedra V.toSaavedra e := by
  change V.left.hom.app J ≫ e.hom =
    D.map e.hom e.hom ≫ (p.μ I I).hom ≫ F.map (U.left.hom.app I)
  rw [U.self, V.self, map_right_left, Category.assoc, h]
  exact (V.right.hom.naturality e.hom).symm

/-- The same comparison regarded as a lax tensorator for the two chosen units. -/
def laxTensorator : letI := U.monoidal; letI := V.monoidal; LaxTensorator F := by
  letI := U.monoidal
  letI := V.monoidal
  exact ⟨fun X Y => (p.μ X Y).hom, p.natural_right, fun X f => p.natural_left X f, p.assoc⟩

/-- Kock 3.11. Apply the monic-action criterion to the invertible maps. -/
theorem lrMap_of_saavedraMap (h : p.SaavedraMap U.toSaavedra V.toSaavedra e) :
    p.LRMap U V e := by
  let := U.monoidal
  let := V.monoidal
  have l := (p.laxTensorator U V).lr_of_mono e.hom h.symm
    (fun X => by
      change Mono (D.right e.hom (F.obj X) ≫ (p.μ I X).hom ≫ F.map (U.left.hom.app X))
      have : IsIso (D.right e.hom (F.obj X)) := (D.tensorRight _).map_isIso e.hom
      infer_instance)
    (fun X => by
      change Mono (D.left (F.obj X) e.hom ≫ (p.μ X I).hom ≫ F.map (U.right.hom.app X))
      have : IsIso (D.left (F.obj X) e.hom) := (D.tensorLeft _).map_isIso e.hom
      infer_instance)
  exact ⟨l.left, l.right⟩

/-- Kock 3.5. Compatibility in either sense, for exactly the same unit map. -/
theorem lrMap_iff_saavedraMap :
    p.LRMap U V e ↔ p.SaavedraMap U.toSaavedra V.toSaavedra e :=
  ⟨fun h => p.saavedraMap_of_left U V e (h.left I), p.lrMap_of_saavedraMap U V e⟩

/-- Kock 3.12. The two tests at the unit imply both families of equations. -/
theorem lrMap_iff_left :
    p.LRMap U V e ↔ D.right e.hom (F.obj I) ≫ (p.μ I I).hom ≫ F.map (U.left.hom.app I) =
      V.left.hom.app (F.obj I) :=
  ⟨fun h => h.left I, fun h => p.lrMap_of_saavedraMap U V e (p.saavedraMap_of_left U V e h)⟩

theorem lrMap_iff_right :
    p.LRMap U V e ↔ D.left (F.obj I) e.hom ≫ (p.μ I I).hom ≫ F.map (U.right.hom.app I) =
      V.right.hom.app (F.obj I) :=
  ⟨fun h => h.right I, fun h => p.lrMap_of_saavedraMap U V e (p.saavedraMap_of_right U V e h)⟩

/-- The existence of any isomorphism suffices for cancellability. Use the
transported unit for cancellation but give the image its own multiplication. -/
def imageUnit (S : A.Saavedra I) (V : D.LR J) (e : J ≅ F.obj I) : D.Saavedra (F.obj I) where
  mul := p.imageMul S
  left := (V.transport e.symm).toSaavedra.left
  right := (V.transport e.symm).toSaavedra.right

omit [A.Coherent] [D.Coherent] in
/-- Kock 3.6. Compatibility is exactly being a map of the indicated units. -/
theorem saavedraMap_iff_compatible :
    p.SaavedraMap U.toSaavedra V.toSaavedra e ↔
    V.toSaavedra.Compatible (p.imageUnit U.toSaavedra V e) e.hom :=
  ⟨fun h => ⟨V.toSaavedra.tensorCancellable e.hom, h⟩, fun h => h.mul⟩

/-- Kock 3.7 and 3.9. If the image is a unit, the compatible map is unique. -/
theorem unique_of_image (S : D.Saavedra (F.obj I)) (hS : S.mul = p.imageMul U.toSaavedra) :
    ∃! i : J ≅ F.obj I, p.LRMap U V i := by
  have iff (i : J ≅ F.obj I) :
      p.LRMap U V i ↔ i.hom = (V.comparison S.toLR).hom := by
    rw [p.lrMap_iff_saavedraMap, ← V.compatible_iff_eq_comparison,
      V.compatible_iff_saavedra, S.toLR_toSaavedra]
    constructor
    · intro hi
      exact ⟨V.toSaavedra.tensorCancellable _, by rw [hS]; exact hi⟩
    · intro hi
      unfold SaavedraMap
      rw [← hS]
      exact hi.mul
  exact ⟨_, (iff _).2 rfl, fun i hi => Iso.ext ((iff i).1 hi)⟩

/-- Kock 3.9. A unit is carried to a unit precisely when a comparison exists. -/
theorem exists_lrMap_iff :
    (∃ i : J ≅ F.obj I, p.LRMap U V i) ↔
      ∃ S : D.Saavedra (F.obj I), S.mul = p.imageMul U.toSaavedra :=
  ⟨fun ⟨i, _⟩ => ⟨p.imageUnit _ V i, rfl⟩, fun ⟨S, hS⟩ => (p.unique_of_image U V S hS).exists⟩

include U V e in
/-- Kock 3.8. The original pair of units can be replaced by any other pair. -/
theorem change_units {I' : C} {J' : H} (U' : A.LR I') (V' : D.LR J') :
    ∃! i : J' ≅ F.obj I', p.LRMap U' V' i :=
  p.unique_of_image U' V' (p.imageUnit _ V'
    (V'.comparison V ≪≫ e ≪≫ F.mapIso (U.comparison U'))) rfl

end CatLib.TensorReassociation.Comparison
