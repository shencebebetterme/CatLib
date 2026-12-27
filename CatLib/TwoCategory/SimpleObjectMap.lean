/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.SimpleObjectClass
public import CatLib.TwoCategory.ObjectEquivalence
public import Mathlib.CategoryTheory.Simple

/-! # Local equivalences on simple object classes

A locally equivalent pseudofunctor reflects object equivalences. The
induced map on classes of simple objects is injective even if the functor
is not essentially surjective on objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
variable {B C : Type*} [Bicategory B] [Bicategory C]
variable (F : B ⥤ᵖ C) (he : ∀ a b, (F.mapFunctor a b).IsEquivalence)

include he in
/-- Isomorphisms of 1-morphisms lift along a local equivalence. -/
theorem nonempty_iso_of_map {a b : B} {f g : a ⟶ b} (i : F.map f ≅ F.map g) :
    Nonempty (f ≅ g) :=
  haveI := he a b
  ⟨(Functor.FullyFaithful.ofFullyFaithful (F.mapFunctor a b)).preimageIso i⟩

include he in
/-- Equivalences of objects lift along a local equivalence. -/
theorem nonempty_equivalence_of_map {a b : B}
    (e : Bicategory.Equivalence (F.obj a) (F.obj b)) :
    Nonempty (Bicategory.Equivalence a b) := by
  have := he a b
  have := he b a
  let u := (F.mapFunctor a b).objPreimage e.hom
  let v := (F.mapFunctor b a).objPreimage e.inv
  let hu : F.map u ≅ e.hom := (F.mapFunctor a b).objObjPreimageIso e.hom
  let hv : F.map v ≅ e.inv := (F.mapFunctor b a).objObjPreimageIso e.inv
  obtain ⟨η⟩ := nonempty_iso_of_map F he (f := 𝟙 a) (g := u ≫ v)
    (F.mapId a ≪≫ e.unit ≪≫ whiskerRightIso hu.symm _ ≪≫ whiskerLeftIso _ hv.symm ≪≫
      (F.mapComp u v).symm)
  obtain ⟨ε⟩ := nonempty_iso_of_map F he (f := v ≫ u) (g := 𝟙 b)
    (F.mapComp v u ≪≫ whiskerRightIso hv _ ≪≫ whiskerLeftIso _ hu ≪≫ e.counit ≪≫
      (F.mapId b).symm)
  exact ⟨.mkOfAdjointifyCounit η ε⟩

namespace SimpleObjectClass
variable [∀ X Y : B, Preadditive (X ⟶ Y)] [∀ X Y : C, Preadditive (X ⟶ Y)]

include he in
theorem simple_iff (X : B) : SimpleObject X ↔ SimpleObject (F.obj X) := by
  have := he X X
  exact (simple_obj_iff (F.mapFunctor X X) (𝟙 X)).symm.trans (Simple.iff_of_iso (F.mapId X))

/-- The induced injection is canonical, independent of any quasi-inverse. -/
def embedding : SimpleObjectClass B ↪ SimpleObjectClass C where
  toFun q := by
    let := (simple_iff F he q.obj).mp inferInstance
    exact of (F.obj q.obj)
  inj' {p q} e := by
    let := (simple_iff F he p.obj).mp inferInstance
    let := (simple_iff F he q.obj).mp inferInstance
    obtain ⟨i⟩ := (of_eq_iff (F.obj p.obj) (F.obj q.obj)).mp e
    exact (of_obj p).symm.trans (((of_eq_iff _ _).mpr
      (nonempty_equivalence_of_map F he i)).trans (of_obj q))

end SimpleObjectClass
end CatLib.TwoCategory
