/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases

/-! # Commensurable subspaces and Tate lattices -/

@[expose] public section

namespace CatLib

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `U` lies in `W` up to finitely many dimensions if a finite-dimensional supplement `F`
makes `W + F` contain `U` (the relation ≺ in Definition 7.10.9). -/
def AlmostContained (U W : Submodule K V) : Prop :=
  ∃ F : Submodule K V, F.FG ∧ U ≤ W ⊔ F

/-- Two subspaces `U` and `W` are commensurable if each is almost contained in the other. -/
def Commensurable (U W : Submodule K V) : Prop :=
  AlmostContained U W ∧ AlmostContained W U

/-- Finite-dimensional errors add under composition of almost inclusions `U ≺ W ≺ Z`. -/
theorem AlmostContained.trans {U W Z : Submodule K V}
    (hUW : AlmostContained U W) (hWZ : AlmostContained W Z) : AlmostContained U Z := by
  obtain ⟨A, hA, hUA⟩ := hUW
  obtain ⟨B, hB, hWB⟩ := hWZ
  refine ⟨B ⊔ A, hB.sup hA, ?_⟩
  simpa [sup_assoc] using hUA.trans (sup_le_sup_right hWB A)

/-- Commensurability of subspaces of `V` is an equivalence relation. -/
theorem commensurable_equivalence : Equivalence (@Commensurable K V _ _ _) where
  refl U := by
    have h : AlmostContained U U := ⟨⊥, Submodule.fg_bot, le_sup_left⟩
    exact ⟨h, h⟩
  symm h := h.symm
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- An indexed family `lattice` of subspaces of `V` as in Definition 7.10.10.
The last two axioms separate vectors from zero and cover every vector, respectively. -/
structure TateLattices (K V ι : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The chosen lattice for each index. -/
  lattice : ι → Submodule K V
  /-- Any two basic lattices differ by finitely many dimensions. -/
  commensurable : ∀ i j, Commensurable (lattice i) (lattice j)
  /-- Each intersection contains a basic lattice. -/
  directed : ∀ i j, ∃ k, lattice k ≤ lattice i ⊓ lattice j
  /-- Only zero belongs to every lattice. -/
  separated : ⨅ i, lattice i = ⊥
  /-- Each individual vector lies in some lattice. -/
  covers : ∀ v : V, ∃ i, v ∈ lattice i

namespace TateLattices

open Filter Topology

variable {ι : Type*} (L : TateLattices K V ι) [TopologicalSpace K] [DiscreteTopology K]

/-- The basic lattices generate a linear topology over the discrete field. -/
theorem submodulesBasis : SubmodulesBasis L.lattice where
  inter := L.directed
  smul v i := by simp [nhds_discrete]

/-- The linear topology of the basic lattices. The covering condition provides a lattice. -/
@[instance_reducible] def topology : TopologicalSpace V :=
  letI : Nonempty ι := (L.covers 0).nonempty
  L.submodulesBasis.topology

theorem hasBasis_zero : (@nhds V L.topology 0).HasBasis (fun _ : ι => True)
    (fun i => (L.lattice i : Set V)) := by
  let : Nonempty ι := (L.covers 0).nonempty
  constructor
  intro U
  rw [L.submodulesBasis.toModuleFilterBasis.toAddGroupFilterBasis.nhds_zero_hasBasis.mem_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, hi⟩
    exact ⟨i, trivial, hi⟩
  · rintro ⟨i, _, hi⟩
    exact ⟨L.lattice i, ⟨i, rfl⟩, hi⟩

theorem topologicalAddGroup : @IsTopologicalAddGroup V L.topology _ := by
  let : Nonempty ι := (L.covers 0).nonempty
  exact L.submodulesBasis.toModuleFilterBasis.toAddGroupFilterBasis.isTopologicalAddGroup

/-- A continuous functional is precisely one that vanishes on a basic lattice. -/
theorem continuous_functional_iff (φ : V →ₗ[K] K) :
    @Continuous V K L.topology _ φ ↔ ∃ i, L.lattice i ≤ LinearMap.ker φ := by
  let := L.topology
  let := L.topologicalAddGroup
  have atZero : Continuous φ ↔ Tendsto φ (𝓝 0) (𝓝 0) :=
    ⟨fun h => by simpa only [ContinuousAt, φ.map_zero] using h.continuousAt (x := 0),
      continuous_of_tendsto_nhds_zero φ⟩
  rw [atZero, nhds_discrete K, tendsto_pure, L.hasBasis_zero.eventually_iff]
  simp only [true_and]
  rfl

variable {W κ : Type*} [AddCommGroup W] [Module K W] (M : TateLattices K W κ)

/-- Continuity is detected by the inverse images of basic target lattices. -/
theorem continuous_linearMap_iff (f : V →ₗ[K] W) :
    @Continuous V W L.topology M.topology f ↔
      ∀ j, ∃ i, L.lattice i ≤ (M.lattice j).comap f := by
  let := L.topology
  let := M.topology
  let := L.topologicalAddGroup
  let := M.topologicalAddGroup
  have atZero : Continuous f ↔ Tendsto f (𝓝 0) (𝓝 0) :=
    ⟨fun h => by simpa only [ContinuousAt, f.map_zero] using h.continuousAt (x := 0),
      continuous_of_tendsto_nhds_zero f⟩
  rw [atZero, L.hasBasis_zero.tendsto_iff M.hasBasis_zero]
  simp only [true_and, true_implies]
  rfl

/-- The image of each basic lattice under a continuous map is contained in any given
target lattice up to a finite-dimensional subspace (BK 7.10.13(iv)). -/
theorem image_almostContained (f : V →ₗ[K] W) (hf : @Continuous V W L.topology M.topology f)
    (i : ι) (j : κ) : AlmostContained ((L.lattice i).map f) (M.lattice j) := by
  obtain ⟨a, ha⟩ := (L.continuous_linearMap_iff M f).mp hf j
  obtain ⟨F, hF, h⟩ := (L.commensurable i a).1
  refine ⟨F.map f, hF.map f, (Submodule.map_mono h).trans ?_⟩
  rw [Submodule.map_sup]
  exact sup_le_sup_right (Submodule.map_le_iff_le_comap.mpr ha) _

end TateLattices

/-- A subspace `X` is a colattice for a basic lattice `U` if their intersection is
finite-dimensional and their sum has finite codimension (Definition 7.10.19). -/
def IsColatticeAt (X U : Submodule K V) : Prop :=
  (X ⊓ U).FG ∧ FiniteDimensional K (V ⧸ (X ⊔ U))

end CatLib
