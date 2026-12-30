/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:47:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.Components
public import CatLib.TensorCategory.Module.ModuleFunctorLinear
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint

/-! # Scalar transformations on an internal direct sum

A scalar on each summand of an internal direct sum of module categories
defines a module endomorphism of the identity. For each individual object
only finitely many summands are needed, even for an infinite family.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsInternalModuleDirectSum

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] {ι : Type*} {S : ι → ObjectProperty M}
    (d : IsInternalModuleDirectSum C S)

include d in
/-- The images of the component inclusions under any additive functor
are jointly epic. -/
theorem map_ext {N : Type*} [Category* N] [Abelian N]
    (F : M ⥤ N) [F.Additive] {X : M} {Y : N} {a b : F.obj X ⟶ Y}
    (test : ∀ i {Z}, S i Z → ∀ f : Z ⟶ X, F.map f ≫ a = F.map f ≫ b) : a = b := by
  obtain ⟨n, V, hv, ⟨e⟩⟩ := d.decompose X
  apply (cancel_epi (F.map e.inv)).mp
  apply FiniteRightAdjoint.mapBiproduct_ext F V
  intro j
  obtain ⟨i, hi⟩ := hv j
  rw [← Category.assoc, ← Category.assoc, ← F.map_comp]
  exact test i hi _

include d in
/-- Two transformations out of an additive functor are determined on the
individual summands, even when the index set is infinite. -/
theorem natTrans_ext {N : Type*} [Category* N] [Abelian N] {F G : M ⥤ N} [F.Additive]
    {a b : F ⟶ G} (h : ∀ i {Z}, S i Z → a.app Z = b.app Z) : a = b := by
  apply NatTrans.ext
  funext X
  apply d.map_ext F
  intro i Z hz f
  rw [a.naturality, b.naturality, h i hz]

include d in
/-- To check two arrows agree, test on all maps out of summands. -/
theorem hom_ext {X Y : M} {a b : X ⟶ Y}
    (test : ∀ i {Z}, S i Z → ∀ f : Z ⟶ X, f ≫ a = f ≫ b) : a = b :=
  d.map_ext (𝟭 M) (X := X) test

variable {k : Type*} [Field k] [Linear k M] (r : ι → k)

/-- The diagonal transformation on one object is characterized by its
composites with arrows out of each summand. -/
def HasScalars {X : M} (a : X ⟶ X) : Prop :=
  ∀ i {Z}, S i Z → ∀ f : Z ⟶ X, f ≫ a = r i • f

include d in
theorem exists_hasScalars (X : M) : ∃ a : X ⟶ X, HasScalars (S := S) r a := by
  classical
  obtain ⟨n, V, hv, ⟨e⟩⟩ := d.decompose X
  choose label hV using hv
  let u := biproduct.map (f := V) (g := V) fun j => r (label j) • 𝟙 (V j)
  refine ⟨e.hom ≫ u ≫ e.inv, ?_⟩
  intro i Z hz f
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Linear.smul_comp]
  apply biproduct.hom_ext
  intro j
  simp only [u, Category.assoc, biproduct.map_π, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id]
  by_cases he : i = label j
  · rw [he]
  · rw [d.orthogonal he hz (hV j) (f ≫ e.hom ≫ biproduct.π V j), smul_zero, smul_zero]

/-- The diagonal endomorphism at a single object. -/
def scalarMap (X : M) : X ⟶ X := (d.exists_hasScalars r X).choose

theorem comp_scalarMap (i : ι) {X Z : M} (hz : S i Z) (f : Z ⟶ X) :
    f ≫ d.scalarMap r X = r i • f :=
  (d.exists_hasScalars r X).choose_spec i hz f

variable [∀ L : C, (actionLeft M L).Additive] [∀ L : C, (actionLeft M L).Linear k]

/-- The scalar assignments commute with every morphism and every translate. -/
def scalarEnd : End (ModuleFunctor.id C M) := End.of {
  hom := {
    app := d.scalarMap r
    naturality := by
      intro X Y f
      change f ≫ d.scalarMap r Y = d.scalarMap r X ≫ f
      apply d.hom_ext
      intro i Z hz g
      rw [← Category.assoc, ← Category.assoc, d.comp_scalarMap r i hz,
        d.comp_scalarMap r i hz, Linear.smul_comp] }
  comm := by
    intro L X
    change 𝟙 _ ≫ d.scalarMap r (L ⊙ₗ X) = (actionLeft M L).map (d.scalarMap r X) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    apply d.map_ext (actionLeft M L) (X := X)
    intro i Z hz g
    refine (d.comp_scalarMap r i (d.stable i L Z hz) ((actionLeft M L).map g)).trans ?_
    rw [← Functor.map_comp, d.comp_scalarMap r i hz, Functor.map_smul] }

theorem scalarEnd_app (i : ι) {X : M} (hx : S i X) :
    (d.scalarEnd r).asHom.hom.app X = r i • 𝟙 X := by
  change d.scalarMap r X = _
  simpa only [Category.id_comp] using d.comp_scalarMap r i hx (𝟙 X)

end CatLib.IsInternalModuleDirectSum
