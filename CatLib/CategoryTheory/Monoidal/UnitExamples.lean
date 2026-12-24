/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:00:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PointUnit
public import CatLib.CategoryTheory.Monoidal.FairUnit

/-! # Two distinctions concerning units

In Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
the claim about arbitrary monic or epic arrows in Remark 2.18 has a
one-object counterexample. For §5, we also exhibit an equivalence over
the base which cannot be an isomorphism of indexing categories.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

namespace AdditiveExample

/-- The one-object category with endomorphism monoid `(ℕ,+)`. -/
inductive Obj where
  | pt

instance : Category Obj where
  Hom _ _ := ℕ
  id _ := 0
  comp f g := f + g
  id_comp _ := Nat.zero_add _
  comp_id _ := Nat.add_zero _
  assoc _ _ _ := Nat.add_assoc _ _ _

/-- Composition and tensor on arrows are both addition. -/
def addition : TensorReassociation Obj where
  tensor _ _ := .pt
  map f g := Nat.add f g
  map_id _ _ := rfl
  map_comp f g p q := Nat.add_add_add_comm f g p q
  α _ _ _ := 𝟙 _
  naturality f g h := (Nat.add_assoc f g h).trans (Nat.zero_add _).symm

instance : addition.Coherent where
  iso _ _ _ := inferInstanceAs (IsIso (𝟙 Obj.pt))
  pent _ _ _ _ := rfl

/-- The unit with identity multiplication. -/
def unit : addition.Saavedra Obj.pt where
  mul := Iso.refl _
  left := {
    preimage f := (f : ℕ)
    map_preimage _ := Nat.zero_add _
    preimage_map _ := Nat.zero_add _ }
  right := {
    preimage f := (f : ℕ)
    map_preimage _ := Nat.add_zero _
    preimage_map _ := Nat.add_zero _ }

/-- The positive generator of the endomorphisms of the unit. -/
def generator : Obj.pt ⟶ Obj.pt := (1 : ℕ)

/-- Remark 2.18 fails even for an arrow that is both monic and epic.
Tensoring with the generator acts by adding one, so misses zero. -/
theorem bimorphism_not_cancellable :
    addition.Cancellable Obj.pt ∧ Mono generator ∧ Epi generator ∧
      ¬ addition.TensorCancellable generator := by
  refine ⟨⟨⟨unit.left⟩, ⟨unit.right⟩⟩, ⟨fun _ _ h => Nat.add_right_cancel h⟩,
    ⟨fun _ _ h => Nat.add_left_cancel h⟩, fun h => ?_⟩
  obtain ⟨n, hn⟩ := (h.left .pt .pt).surjective (𝟙 _)
  exact Nat.one_ne_zero (Nat.eq_zero_of_add_eq_zero_right (show Nat.add 1 n = 0 from hn))

end AdditiveExample

namespace FairExample

/-- A contractible category with two objects and strict multiplication
given by the left projection. -/
def two : TensorReassociation (Codiscrete Bool) where
  tensor x _ := x
  map _ _ := ()
  map_id _ _ := rfl
  map_comp _ _ _ _ := rfl
  α _ _ _ := ()
  naturality _ _ _ := rfl

instance : two.Coherent where
  iso _ _ _ := ⟨⟨(), rfl, rfl⟩⟩
  pent _ _ _ _ := rfl

instance : pointTensor.Coherent where
  iso _ _ _ := ⟨⟨(), rfl, rfl⟩⟩
  pent _ _ _ _ := rfl

/-- The constant map to the point is strictly multiplicative. -/
def comparison : two.Comparison pointTensor ((Functor.const _).obj (Codiscrete.mk ())) where
  μ _ _ := Iso.refl _
  natural _ _ := rfl
  assoc _ _ _ := rfl

theorem gentle : pointTensor.Gentle ((Functor.const (Codiscrete Bool)).obj (Codiscrete.mk ())) :=
  (pointTensor.gentle_iff _ ⟨true⟩).mpr
    ⟨⟨codiscreteFullyFaithful _⟩, ⟨codiscreteFullyFaithful _⟩⟩

/-- The comparison of §5.5 can be an equivalence without there being
any isomorphism at all between the two indexing categories. -/
theorem equivalent_not_isomorphic :
    Nonempty (Codiscrete Bool ≌ pointTensor.LRUnit) ∧
      IsEmpty (Cat.of (Codiscrete Bool) ≅ Cat.of pointTensor.LRUnit) := by
  refine ⟨⟨comparison.fairEquivalence gentle ⟨true⟩⟩, ⟨fun e => ?_⟩⟩
  have single (x y : pointTensor.LRUnit) : x = y := by
    rcases x with ⟨⟨⟨⟩⟩, x⟩
    rcases y with ⟨⟨⟨⟩⟩, y⟩
    exact congrArg (LRUnit.mk _) (LR.ext_left (Subsingleton.elim _ _))
  let F := e.hom.toFunctor
  have h (x : Codiscrete Bool) : e.inv.toFunctor.obj (F.obj x) = x :=
    congrArg (fun g : Cat.of (Codiscrete Bool) ⟶ Cat.of (Codiscrete Bool) => g.toFunctor.obj x)
      e.hom_inv_id
  have t : Codiscrete.mk true = Codiscrete.mk false :=
    (h _).symm.trans ((congrArg e.inv.toFunctor.obj (single _ _)).trans (h _))
  cases t

end FairExample

end CatLib.TensorReassociation
