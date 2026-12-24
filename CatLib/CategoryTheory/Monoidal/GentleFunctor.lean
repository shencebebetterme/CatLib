/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:57:10 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitLift
public import Mathlib.CategoryTheory.Products.Basic

/-! # Gentle functors from a contractible category

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
Lemma 5.1. Both tensor actions are fully faithful precisely when one chosen
object has cancellable image.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorReassociation
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {C H : Type*} [Category* C] [Category* H] (A : TensorReassociation C) (F : H ⥤ C)

/-- The action on the left. -/
def actLeft : H × C ⥤ C where
  obj X := A.tensor (F.obj X.1) X.2
  map f := A.map (F.map f.1) f.2
  map_id X := by change A.map (F.map (𝟙 _)) (𝟙 _) = _; rw [F.map_id, A.map_id]
  map_comp f g := by
    change A.map (F.map (f.1 ≫ g.1)) (f.2 ≫ g.2) = _
    rw [F.map_comp, ← A.map_comp]

/-- The action on the right. -/
def actRight : C × H ⥤ C where
  obj X := A.tensor X.1 (F.obj X.2)
  map f := A.map f.1 (F.map f.2)
  map_id X := by change A.map (𝟙 _) (F.map (𝟙 _)) = _; rw [F.map_id, A.map_id]
  map_comp f g := by
    change A.map (f.1 ≫ g.1) (F.map (f.2 ≫ g.2)) = _
    rw [F.map_comp, ← A.map_comp]

/-- Kock's two full faithfulness conditions. -/
def Gentle : Prop :=
  Nonempty (A.actLeft F).FullyFaithful ∧ Nonempty (A.actRight F).FullyFaithful

/-- Cancellability of a single object. -/
def Cancellable (I : C) : Prop :=
  Nonempty (A.tensorLeft I).FullyFaithful ∧ Nonempty (A.tensorRight I).FullyFaithful

variable {A F}

theorem Cancellable.of_iso {I J : C} (h : A.Cancellable I) (i : I ≅ J) : A.Cancellable J := by
  obtain ⟨⟨l⟩, ⟨r⟩⟩ := h
  exact ⟨⟨l.ofIso (NatIso.ofComponents (fun X => (A.tensorRight X).mapIso i)
    (fun f => A.exchange i.hom f))⟩,
    ⟨r.ofIso (NatIso.ofComponents (fun X => (A.tensorLeft X).mapIso i)
      (fun f => (A.exchange f i.hom).symm))⟩⟩

/-- The unique isomorphism between objects in an indiscrete category. -/
def uniqueIso [∀ i j : H, Unique (i ⟶ j)] (i j : H) : i ≅ j where
  hom := default
  inv := default
  hom_inv_id := Subsingleton.elim _ _
  inv_hom_id := Subsingleton.elim _ _

private theorem bijective_snd {X Y Z : Type*} [Unique X] (f : X × Y → Z) (x : X) :
    Function.Bijective f ↔ Function.Bijective (fun y => f (x, y)) := by
  have b : Function.Bijective (fun y : Y => (x, y)) :=
    ⟨fun _ _ h => congrArg Prod.snd h, fun z => ⟨z.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  exact b.of_comp_iff f |>.symm

private theorem bijective_fst {X Y Z : Type*} [Unique Y] (f : X × Y → Z) (y : Y) :
    Function.Bijective f ↔ Function.Bijective (fun x => f (x, y)) := by
  have b : Function.Bijective (fun x : X => (x, y)) :=
    ⟨fun _ _ h => congrArg Prod.fst h, fun z => ⟨z.1, Prod.ext rfl (Subsingleton.elim _ _)⟩⟩
  exact b.of_comp_iff f |>.symm

variable [∀ i j : H, Unique (i ⟶ j)]

/-- A gentle functor maps every object of an indiscrete category to a cancellable object. -/
theorem Gentle.cancellable (h : A.Gentle F) (i : H) : A.Cancellable (F.obj i) := by
  rw [Gentle, Functor.FullyFaithful.nonempty_iff_map_bijective,
    Functor.FullyFaithful.nonempty_iff_map_bijective] at h
  rw [Cancellable, Functor.FullyFaithful.nonempty_iff_map_bijective,
    Functor.FullyFaithful.nonempty_iff_map_bijective]
  constructor
  · intro X Y
    have b := (bijective_snd _ (𝟙 i)).mp (h.1 (i, X) (i, Y))
    change Function.Bijective (fun f : X ⟶ Y => A.map (F.map (𝟙 i)) f) at b
    rw [F.map_id] at b
    exact b
  · intro X Y
    have b := (bijective_fst _ (𝟙 i)).mp (h.2 (X, i) (Y, i))
    change Function.Bijective (fun f : X ⟶ Y => A.map f (F.map (𝟙 i))) at b
    rw [F.map_id] at b
    exact b

variable (A F) in
/-- Kock 5.1. A single cancellable image suffices for both functors. -/
theorem gentle_iff (i : H) : A.Gentle F ↔ A.Cancellable (F.obj i) := by
  refine ⟨fun h => h.cancellable i, fun h => ?_⟩
  have cancel (j k : H) : A.TensorCancellable (F.map (uniqueIso j k).hom) := by
    obtain ⟨⟨l⟩, ⟨r⟩⟩ := h.of_iso (F.mapIso (uniqueIso i j))
    exact tensorCancellable_of_isIso l r _
  rw [Gentle, Functor.FullyFaithful.nonempty_iff_map_bijective,
    Functor.FullyFaithful.nonempty_iff_map_bijective]
  constructor
  · rintro ⟨j, X⟩ ⟨k, Y⟩
    exact (bijective_snd _ (uniqueIso j k).hom).mpr ((cancel j k).left X Y)
  · rintro ⟨X, j⟩ ⟨Y, k⟩
    exact (bijective_fst _ (uniqueIso j k).hom).mpr ((cancel j k).right X Y)

/-- The canonical category of all units acts gently, including the empty case. -/
theorem LRUnit.gentle (A : TensorReassociation C) [A.Coherent] : A.Gentle (forget A) := by
  by_cases h : Nonempty A.LRUnit
  · obtain ⟨i⟩ := h
    exact (A.gentle_iff _ i).mpr ⟨⟨i.unit.toSaavedra.left⟩, ⟨i.unit.toSaavedra.right⟩⟩
  · rw [Gentle, Functor.FullyFaithful.nonempty_iff_map_bijective,
      Functor.FullyFaithful.nonempty_iff_map_bijective]
    exact ⟨fun X => (h ⟨X.1⟩).elim, fun X => (h ⟨X.2⟩).elim⟩

end CatLib.TensorReassociation
