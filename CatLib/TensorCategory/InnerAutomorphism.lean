/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:54:13 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SkeletonUnits
public import CatLib.TensorCategory.TensorAutoequivalence
public import CatLib.TensorCategory.Center.LineCrossing

/-! # The homomorphism of inner tensor autoequivalences

Conjugation by an invertible object gives a linear tensor autoequivalence.
Its class depends only on the invertible class, and tensoring two objects
corresponds to composing their conjugation functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorAutEquivClass CentralEnd.Inner
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {X Y : C}

namespace IsTensorInvertible

def inner (h : IsTensorInvertible X) : LinearTensorAutoequivalence k C where
  functor := h.conjugation
  additive := by unfold conjugation; infer_instance
  linear := by unfold conjugation; infer_instance

theorem inner_congr (a : IsTensorInvertible X) (b : IsTensorInvertible Y) (e : X ≅ Y) :
    of (a.inner k) = of (b.inner k) :=
  of_eq_iff.mpr <| (b.isomorphic_conjugation_iff a.conjugation).mpr
    ⟨a.conjugationCrossing.transport e⟩

theorem inner_tensor (a : IsTensorInvertible X) (b : IsTensorInvertible Y) :
    of ((a.tensor b).inner k) = of (a.inner k) * of (b.inner k) := by
  rw [of_mul,eq_comm,of_eq_iff]
  exact ((a.tensor b).isomorphic_conjugation_iff (b.conjugation ⋙ a.conjugation)).mpr
    ⟨(a.conjugationCrossing.whisker b.conjugation).comp b.conjugationCrossing⟩

end IsTensorInvertible

open IsTensorInvertible

variable (C) in
/-- The inner action of the group of invertible classes. -/
def innerHom : (Skeleton C)ˣ →* TensorAutEquivClass k C :=
  descend (fun h => of (h.inner k)) (inner_congr k) (inner_tensor k)

theorem innerHom_classOf (h : IsTensorInvertible X) :
    innerHom k C h.classOf = of (h.inner k) :=
  descend_apply (fun t => of (t.inner k)) (inner_congr k) (inner_tensor k) h

theorem innerHom_eq_iff (h : IsTensorInvertible X) (F : LinearTensorAutoequivalence k C) :
    innerHom k C h.classOf = of F ↔ Nonempty (Intertwiner F.functor (𝟭 C) X) := by
  rw [innerHom_classOf,eq_comm,of_eq_iff]
  exact h.isomorphic_conjugation_iff F.functor

theorem innerHom_eq_one_iff (h : IsTensorInvertible X) :
    innerHom k C h.classOf = 1 ↔ Nonempty (HalfBraiding X) := by
  rw [innerHom_classOf,eq_comm]
  exact of_eq_iff (F := ⟨𝟭 C⟩) (G := h.inner k) |>.trans h.trivial_conjugation_iff

end CatLib
