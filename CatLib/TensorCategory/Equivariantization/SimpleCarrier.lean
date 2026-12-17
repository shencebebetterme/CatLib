/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:53:15 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Adjunction
public import CatLib.CategoryTheory.Abelian.FiniteProjectiveGenerator
public import CatLib.CategoryTheory.Semisimple.Closure
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-! # The simple constituents of an equivariant object (EGNO 4.15.8–9)

For simple `Y` in the equivariantization, any simple subobject `X` of its
underlying object generates `Y` by induction. Forgetting gives a quotient
of the direct sum of translates of `X`. These are simple, so the quotient
splits in the original category, even when the group order is zero in the field.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C] [Abelian C]

/-- Every translate of a nonzero map into an equivariant object is nonzero. -/
theorem act_comp_u_ne_zero {X : C} {Y : EquivariantObject G C} {f : X ⟶ Y.obj}
    (hf : f ≠ 0) (g : G) : (act C g).map f ≫ (Y.u g).hom ≠ 0 := by
  intro h
  apply hf
  apply (act C g).map_eq_zero_iff.mp
  exact (cancel_mono (Y.u g).hom).mp (by simpa using h)

section Linear
variable (k : Type*) [Field k] [Linear k C] [∀ g : G, (act C g).Linear k]

/-- Transport a multiplicity space along the group action and then use the
equivariant structure to identify the target with the original object. -/
def homActObjEquiv (X : C) (Y : EquivariantObject G C) (g : G) :
    (X ⟶ Y.obj) ≃ₗ[k] ((act C g).obj X ⟶ Y.obj) :=
  (LinearEquiv.ofBijective ((act C g).mapLinearMap k)
    ⟨(act C g).map_injective, (act C g).map_surjective⟩).trans
    (Linear.homCongr k (Iso.refl _) (Y.u g))

@[simp] theorem homActObjEquiv_apply (X : C) (Y : EquivariantObject G C) (g : G)
    (f : X ⟶ Y.obj) : homActObjEquiv k X Y g f = (act C g).map f ≫ (Y.u g).hom := by
  change (𝟙 _ ≫ (act C g).map f) ≫ (Y.u g).hom = _
  rw [Category.id_comp]

/-- The dimension of the multiplicity space is constant along an orbit. -/
theorem finrank_hom_act_obj (X : C) (Y : EquivariantObject G C) (g : G) :
    Module.finrank k ((act C g).obj X ⟶ Y.obj) = Module.finrank k (X ⟶ Y.obj) :=
  (homActObjEquiv k X Y g).finrank_eq.symm

end Linear

variable [Finite G]

/-- A nonzero map into the underlying object of a simple equivariant object
extends to an epimorphism from the induced object. -/
theorem inductionDesc_epi_of_simple {X : C} {Y : EquivariantObject G C} [Simple Y]
    {f : X ⟶ Y.obj} (hf : f ≠ 0) : Epi (inductionDesc (Y := Y) f) := by
  apply epi_of_nonzero_to_simple
  intro h
  apply hf
  rw [← inductionι_desc (Y := Y) f, h, zero_hom, comp_zero]

/-- The underlying orbit sum of a simple object is a finite sum of simples.
Reindexing by `Fin` allows the group to live in an arbitrary universe. -/
theorem semisimple_obj_induction (G : Type*) [Group G] [Finite G] [CategoricalGroupAction G C]
    (X : C) [Simple X] : IsFiniteSemisimple ((induction G C).obj X).obj := by
  classical
  let := Fintype.ofFinite G
  let e := Fintype.equivFin G
  change IsFiniteSemisimple (⨁ orbit G X)
  exact ⟨_, orbit G X ∘ e.symm, fun i => simple_obj (act C (e.symm i)) X,
    ⟨biproduct.whiskerEquiv e (fun i => eqToIso (by simp))⟩⟩

/-- The induced epimorphism splits after forgetting equivariance. This uses
only finite length of the underlying object, not Maschke's theorem. -/
theorem semisimple_obj_and_split {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {f : X ⟶ Y.obj} (hf : f ≠ 0) (finite : HasFiniteLength Y.obj) :
    IsFiniteSemisimple Y.obj ∧ IsSplitEpi (inductionDesc (Y := Y) f).hom := by
  have := inductionDesc_epi_of_simple (Y := Y) hf
  have : Epi (inductionDesc (Y := Y) f).hom := (forget G C).map_epi (inductionDesc (Y := Y) f)
  exact (semisimple_obj_induction G X).quotient _ finite

variable (k : Type*) [Field k] [Linear k C] [LocallyFinite k C]
include k

/-- Forgetting a simple equivariant object gives a semisimple object of the
original category, even if the original category has nonsplit extensions. -/
theorem semisimple_obj_of_simple (Y : EquivariantObject G C) [Simple Y] :
    IsFiniteSemisimple Y.obj := by
  have nz : ¬ IsZero Y.obj := fun z => id_nonzero Y (Hom.ext (z.eq_of_src _ _))
  have finite := LocallyFinite.finite_length (k := k) Y.obj
  obtain ⟨X, sx, f, mf⟩ := finite.exists_simple_mono nz
  have hf : f ≠ 0 := fun h => Simple.not_isZero X (IsZero.of_mono_eq_zero f h)
  exact (semisimple_obj_and_split (Y := Y) hf finite).1

/-- A simple constituent of the underlying object is a translate of any
one of its simple constituents. Project the splitting to a nonzero coordinate. -/
theorem exists_iso_act_of_nonzero {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {f : X ⟶ Y.obj} (hf : f ≠ 0) {Z : C} [Simple Z] {t : Z ⟶ Y.obj} (ht : t ≠ 0) :
    ∃ g : G, Nonempty (Z ≅ (act C g).obj X) := by
  have split := (semisimple_obj_and_split (Y := Y) hf
    (LocallyFinite.finite_length (k := k) Y.obj)).2
  let p := (inductionDesc (Y := Y) f).hom
  let i : Z ⟶ ⨁ orbit G X := t ≫ section_ p
  have nz : i ≠ 0 := by
    intro h
    exact ht (by simpa [i] using congrArg (· ≫ p) h)
  obtain ⟨g, hg⟩ : ∃ g : G, i ≫ biproduct.π (orbit G X) g ≠ 0 := by
    by_contra! h
    apply nz
    apply biproduct.hom_ext
    intro g
    rw [h g, zero_comp]
  have : Simple (orbit G X g) := simple_obj (act C g) X
  have := isIso_of_hom_simple hg
  exact ⟨g, ⟨asIso (i ≫ biproduct.π (orbit G X) g)⟩⟩

/-- Precisely the simple objects in the orbit of `X` occur in the carrier of `Y`. -/
theorem exists_nonzero_iff_orbit {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {f : X ⟶ Y.obj} (hf : f ≠ 0) (Z : C) [Simple Z] :
    (∃ t : Z ⟶ Y.obj, t ≠ 0) ↔ ∃ g : G, Nonempty (Z ≅ (act C g).obj X) := by
  constructor
  · rintro ⟨t, ht⟩
    exact exists_iso_act_of_nonzero k (Y := Y) hf ht
  · rintro ⟨g, ⟨e⟩⟩
    refine ⟨e.hom ≫ (act C g).map f ≫ (Y.u g).hom, fun h => ?_⟩
    exact act_comp_u_ne_zero (Y := Y) hf g ((cancel_epi e.hom).mp (by simpa using h))

end CatLib.EquivariantObject
