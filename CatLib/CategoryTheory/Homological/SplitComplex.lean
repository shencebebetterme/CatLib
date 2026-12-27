/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1462.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Category.ModuleCat.Projective

@[expose] public section

/-!
# Lifting homology maps using split cycles

If the source cycle inclusions and target homology projections split, any family
of maps between homology objects lifts to a chain map. Over a field, complexes with isomorphic homology in every degree are joined by a chain map
inducing any prescribed isomorphisms in homology.

## Main results

* `HomologicalComplex.exists_homologyMap_eq`: every family of maps in homology comes from a chain map.
* `HomologicalComplex.exists_quasiIso_of_homology_iso`: isomorphic homologies give a quasi-isomorphism.
-/

open CategoryTheory Limits

namespace HomologicalComplex

universe v u

variable {ι : Type*} {c : ComplexShape ι}

/-- A family of homology maps lifts if the source cycle inclusions and target
homology projections split. Neither a field nor boundedness is required. -/
theorem exists_homologyMap_eq_of_split {C : Type*} [Category* C] [HasZeroMorphisms C]
    {A B : HomologicalComplex C c} [∀ i, A.HasHomology i] [∀ i, B.HasHomology i]
    [∀ i, IsSplitMono (A.iCycles i)] [∀ i, IsSplitEpi (B.homologyπ i)]
    (φ : ∀ i, A.homology i ⟶ B.homology i) :
    ∃ f : A ⟶ B, ∀ i, homologyMap f i = φ i := by
  let r := fun i => retraction (A.iCycles i)
  let s := fun i => section_ (B.homologyπ i)
  have hr (i) : A.iCycles i ≫ r i = 𝟙 _ := IsSplitMono.id _
  have hs (i) : s i ≫ B.homologyπ i = 𝟙 _ := IsSplitEpi.id _
  let f : A ⟶ B :=
    { f := fun i => r i ≫ A.homologyπ i ≫ φ i ≫ s i ≫ B.iCycles i
      comm' := fun i j _ => by
        simp only [Category.assoc, HomologicalComplex.iCycles_d, comp_zero]
        rw [← A.toCycles_i i j, Category.assoc, reassoc_of% (hr j), ← Category.assoc,
          A.toCycles_comp_homologyπ, zero_comp] }
  refine ⟨f, fun i => (cancel_epi (A.homologyπ i)).1 ?_⟩
  have hc : HomologicalComplex.cyclesMap f i = A.homologyπ i ≫ φ i ≫ s i := by
    rw [← cancel_mono (B.iCycles i), HomologicalComplex.cyclesMap_i]
    simp [f, reassoc_of% (hr i)]
  rw [HomologicalComplex.homologyπ_naturality, hc, Category.assoc, Category.assoc, hs i,
    Category.comp_id]

variable {k : Type u} [Field k] {A B : HomologicalComplex (ModuleCat.{v} k) c}

/-- Over a field every homology map is induced by a chain map. -/
theorem exists_homologyMap_eq (φ : ∀ i, A.homology i ⟶ B.homology i) :
    ∃ f : A ⟶ B, ∀ i, homologyMap f i = φ i := by
  have : ∀ i, IsSplitMono (A.iCycles i) := fun i => by
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (A.iCycles i).hom
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective _).1 inferInstance))
    exact IsSplitMono.mk' ⟨ModuleCat.ofHom g, ModuleCat.hom_ext hg⟩
  have : ∀ i, IsSplitEpi (B.homologyπ i) := fun i =>
    IsSplitEpi.mk' ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp _ _⟩
  exact exists_homologyMap_eq_of_split φ

/-- Over a field, complexes with isomorphic homology in every degree are quasi-isomorphic by a
single chain map. -/
theorem exists_quasiIso_of_homology_iso (φ : ∀ i, A.homology i ≅ B.homology i) :
    ∃ f : A ⟶ B, QuasiIso f := by
  obtain ⟨f, hf⟩ := exists_homologyMap_eq fun i => (φ i).hom
  refine ⟨f, ⟨fun i => ?_⟩⟩
  rw [quasiIsoAt_iff_isIso_homologyMap, hf i]
  infer_instance

end HomologicalComplex
