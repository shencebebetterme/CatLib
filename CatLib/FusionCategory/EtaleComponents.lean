/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:23:42 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.TensorClass
public import CatLib.FusionCategory.AlgebraComponents
public import CatLib.FusionCategory.EtaleDecomposition

/-! # Uniqueness of connected components

A finite product of connected algebras has as many factors as the
dimension of its vacuum space. This applies to every étale algebra
over an algebraically closed field, including the zero algebra.
The factors and their projection maps are unique up to permutation
and compatible algebra isomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory AlgebraBlocks
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace AlgebraBlock
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A : C} [MonObj A] {I : Type*} [Fintype I] {V : I → C} [∀ i, MonObj (V i)]
    (e : A ≅ ⨁ V) (h : ∀ i, IsMonHom (e.hom ≫ biproduct.π V i))

/-- A biproduct projection that is also a unital algebra map. -/
def projectionHom (i : I) : Mon.mk A ⟶ Mon.mk (V i) := by
  have := h i
  exact Mon.ofHom (e.hom ≫ biproduct.π V i)

/-- The algebra block defined by a multiplicative projection. -/
def ofBiproduct (i : I) : AlgebraBlock (projectionHom e h i) :=
  Frame.algebraBlock (V := fun j => Mon.mk (V j)) (A := Mon.mk A)
    (Frame.ofIso e) (projectionHom e h) (fun _ => rfl) i

theorem sum_projections :
    ∑ i, (projectionHom e h i).hom ≫ (ofBiproduct e h i).ι = 𝟙 A :=
  (Frame.ofIso e).total

theorem orthogonal (i j : I) (ne : i ≠ j) :
    (ofBiproduct e h i).ι ≫ (projectionHom e h j).hom = 0 :=
  (Frame.ofIso e).diff ne

/-- An algebra map to a connected target factors through exactly one
projection. The equivalence sends a map on a factor to its composite
with the corresponding projection. -/
def biproductHomEquiv {D : Mon C} (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1) :
    (Σ i, Mon.mk (V i) ⟶ D) ≃ (Mon.mk A ⟶ D) :=
  factorEquiv (ofBiproduct e h) (sum_projections e h) (orthogonal e h) d

@[simp] theorem biproductHomEquiv_apply {D : Mon C} (d : Module.finrank k (𝟙_ C ⟶ D.X) = 1)
    (i : I) (f : Mon.mk (V i) ⟶ D) :
    biproductHomEquiv e h d ⟨i, f⟩ = projectionHom e h i ≫ f := rfl

include e in
omit [MonObj A] [∀ i, MonObj (V i)] in
/-- The number of connected factors equals the vacuum multiplicity. -/
theorem card_factors (v : ∀ i, Module.finrank k (𝟙_ C ⟶ V i) = 1) :
    Fintype.card I = Module.finrank k (𝟙_ C ⟶ A) := by
  rw [(Linear.homCongr k (Iso.refl (𝟙_ C)) e).finrank_eq,
    CategoryTheory.Semisimple.finrank_hom_biproduct_eq_sum]
  simp [v]

end AlgebraBlock

open AlgebraBlock

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    [BraidedCategory C] {A : C} [MonObj A]

/-- Any two connected étale decompositions identify all projections
after relabeling and transporting along algebra isomorphisms. -/
theorem connected_decomposition_unique
    {I J : Type*} [Fintype I] [Fintype J]
    {V : I → C} {W : J → C} [∀ i, MonObj (V i)] [∀ j, MonObj (W j)]
    (e : A ≅ ⨁ V) (f : A ≅ ⨁ W)
    (h : ∀ i, IsConnectedEtaleAlgebraObject k (V i) ∧ IsMonHom (e.hom ≫ biproduct.π V i))
    (r : ∀ j, IsConnectedEtaleAlgebraObject k (W j) ∧ IsMonHom (f.hom ≫ biproduct.π W j)) :
    ∃ σ : I ≃ J, ∀ i, ∃ u : V i ≅ W (σ i), IsMonHom u.hom ∧
      (e.hom ≫ biproduct.π V i) ≫ u.hom = f.hom ≫ biproduct.π W (σ i) := by
  let a := fun i => (h i).2
  let b := fun j => (r j).2
  obtain ⟨σ, t⟩ := exists_matching (ofBiproduct e a) (sum_projections e a) (orthogonal e a)
    (ofBiproduct f b) (sum_projections f b) (orthogonal f b)
    (fun i => (h i).1.2) (fun j => (r j).1.2)
  refine ⟨σ, fun i => ?_⟩
  obtain ⟨u, hu⟩ := t i
  exact ⟨(Mon.forget C).mapIso u, u.hom.isMonHom_hom, congrArg Mon.Hom.hom hu⟩

variable (k) in
/-- An étale algebra decomposes into precisely as many connected factors
as its vacuum multiplicity. -/
theorem IsEtaleAlgebraObject.connected_components [IsAlgClosed k] (a : IsEtaleAlgebraObject A) :
    ∃ (V : Fin (Module.finrank k (𝟙_ C ⟶ A)) → C) (_ : ∀ j, MonObj (V j)) (e : A ≅ ⨁ V),
      ∀ j, IsConnectedEtaleAlgebraObject k (V j) ∧ IsMonHom (e.hom ≫ biproduct.π V j) := by
  obtain ⟨n, V, m, e, h⟩ := a.exists_connected_decomposition k
  have eq := card_factors e (fun i => (h i).1.2)
  rw [Fintype.card_fin] at eq
  subst n
  exact ⟨V, m, e, h⟩

end CatLib
