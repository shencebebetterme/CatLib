/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Biequivalence

/-! # Lifting object equivalences with prescribed comparisons

Under a local equivalence, the two arrows of any adjoint equivalence
have simultaneous lifts. The isomorphisms comparing the lifted arrows
with the original arrows are retained.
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
/-- Lift both arrows of an object equivalence up to specified isomorphisms. -/
theorem exists_equivalence_of_map {a b : B}
    (e : Bicategory.Equivalence (F.obj a) (F.obj b)) :
    ∃ E : Bicategory.Equivalence a b, Nonempty (F.map E.hom ≅ e.hom) ∧
      Nonempty (F.map E.inv ≅ e.inv) := by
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
  exact ⟨.mkOfAdjointifyCounit η ε,⟨hu⟩,⟨hv⟩⟩

include he in
/-- Equivalences of objects lift along a local equivalence. -/
theorem nonempty_equivalence_of_map {a b : B}
    (e : Bicategory.Equivalence (F.obj a) (F.obj b)) :
    Nonempty (Bicategory.Equivalence a b) :=
  ⟨(exists_equivalence_of_map F he e).choose⟩

end CatLib.TwoCategory
