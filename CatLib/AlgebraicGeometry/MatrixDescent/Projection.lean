/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:17:45 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MatrixCoset
public import CatLib.AlgebraicGeometry.MatrixDescent.Frames
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Stabilization of finite comparison problems

Fix the matrix on one object. Among the projections of the comparison
spaces for finite subdiagrams, choose one with maximal vanishing ideal.
Every larger finite subdiagram has the very same projection, since the
two cosets have the same vanishing ideal and are parametrized by points
of finite type algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine.MatrixDescent

open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
variable {ι : Type*} {d : ι → ℕ} {K L : Type*} [Field K] [Field L]

variable (σ τ : K →+* L)

/-- Comparison matrices for a finite collection of arrows. -/
def comparisons (D : Finset (Arrow d K)) : Set (Frames d L) :=
  {g | ∀ a ∈ D, a.Intertwines σ τ g}

/-- All possible comparison matrices on the chosen object. -/
def projection (x : ι) (D : Finset (Arrow d K)) : Set (GL (Fin (d x)) L) :=
  (fun g => g x) '' comparisons σ τ D

theorem projection_anti (x : ι) : Antitone (projection (d := d) σ τ x) := by
  rintro D E h _ ⟨g,hg,rfl⟩
  exact ⟨g,fun a ha => hg a (h ha),rfl⟩

theorem projection_triple (x : ι) (D : Finset (Arrow d K)) :
    ∀ u ∈ projection σ τ x D, ∀ v ∈ projection σ τ x D, ∀ w ∈ projection σ τ x D,
      u * v⁻¹ * w ∈ projection σ τ x D := by
  rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ _ ⟨l,hl,rfl⟩
  exact ⟨g * h⁻¹ * l,fun a ha => (hg a ha).triple (hh a ha) (hl a ha),rfl⟩

variable [DecidableEq ι]

/-- The chosen object and all variables of the finite collection. -/
def objects (x : ι) (D : Finset (Arrow d K)) : Finset ι :=
  insert x (D.biUnion Arrow.support)

omit [Field K] in
theorem support_sub (x : ι) {D : Finset (Arrow d K)} (a : Arrow d K) (ha : a ∈ D) :
    a.support ⊆ objects x D :=
  (Finset.subset_biUnion_of_mem Arrow.support ha).trans (Finset.subset_insert _ _)

/-- Polynomial functions in all finitely many matrix entries and inverses. -/
def functions (x : ι) (D : Finset (Arrow d K)) :=
  Algebra.adjoin L (entries (fun g : comparisons σ τ D => g.val) (objects x D))

instance functions_finiteType (x : ι) (D : Finset (Arrow d K)) :
    Algebra.FiniteType L (functions σ τ x D) :=
  Algebra.FiniteType.adjoin_of_finite (entries_finite _ _)

def parameter (x : ι) (D : Finset (Arrow d K)) :
    MatrixCoset.Parametrization (projection σ τ x D) (functions σ τ x D) where
  entry i j := ⟨fun g => g.val x i j,
    Algebra.subset_adjoin (mem_entries _ (Finset.mem_insert_self _ _) i j)⟩
  image φ := by
    let p : Specialization (comparisons σ τ D) L L :=
      ⟨(functions σ τ x D).toSubring,φ.toRingHom⟩
    let g := fun h : comparisons σ τ D => h.val
    obtain ⟨v,hv⟩ := p.exists_frames (g := g) (objects x D) Algebra.subset_adjoin
    refine ⟨v x,⟨v,?_,rfl⟩,?_⟩
    · intro a ha
      have e (b : L) : p.Evaluates (fun _ => b) b :=
        ⟨(functions σ τ x D).algebraMap_mem b,φ.commutes b⟩
      exact p.intertwines a (support_sub x a ha) hv (σ := σ) (τ := τ)
        (fun h => h.property a ha) (fun i j => e _) (fun i j => e _)
    · intro i j
      obtain ⟨_,e⟩ := hv x (Finset.mem_insert_self _ _) i j
      exact e
  surj h hh := by
    obtain ⟨g,hg,rfl⟩ := hh
    exact ⟨(Pi.evalAlgHom L _ (⟨g,hg⟩ : comparisons σ τ D)).comp
      (functions σ τ x D).val,fun _ _ => rfl⟩

/-- Finite satisfiability of the intertwining constraints. -/
def Consistent (S : Set (Arrow d K)) :=
  ∀ D : Finset (Arrow d K), (↑D : Set (Arrow d K)) ⊆ S → (comparisons σ τ D).Nonempty

open MatrixCoset

omit [DecidableEq ι] in
/-- The possible comparisons on one object stabilize on a finite subdiagram. -/
theorem stable_projection [IsAlgClosed L] (x : ι) (S : Set (Arrow d K))
    (h : Consistent σ τ S) :
    ∃ D : Finset (Arrow d K), (↑D : Set (Arrow d K)) ⊆ S ∧
      ∀ E : Finset (Arrow d K), (↑E : Set (Arrow d K)) ⊆ S → D ⊆ E →
        projection σ τ x E = projection σ τ x D := by
  classical
  let I (D : Finset (Arrow d K)) := vanishing (projection σ τ x D)
  let T := {J | ∃ D : Finset (Arrow d K), (↑D : Set (Arrow d K)) ⊆ S ∧ I D = J}
  obtain ⟨_,⟨D,hD,rfl⟩,maxD⟩ := wellFounded_gt.has_min T
    ⟨I ∅,∅,by simp,rfl⟩
  refine ⟨D,hD,fun E hE sub => ?_⟩
  have le : I D ≤ I E := vanishing_anti (projection_anti σ τ x sub)
  have eq : I E = I D := (le.eq_or_lt.resolve_right (maxD (I E) ⟨E,hE,rfl⟩)).symm
  let : Nonempty (comparisons σ τ E) := (h E hE).to_subtype
  exact Parametrization.eq_of_vanishing (projection_anti σ τ x sub) eq
    (projection_triple σ τ x E) (projection_triple σ τ x D) (parameter σ τ x E)

end CatLib.Affine.MatrixDescent
