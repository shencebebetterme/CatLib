/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:43:14 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.WeightBasis
public import Mathlib.Algebra.DirectSum.Module

/-! # Integral weight spaces via projectors

A complete family of homogeneous projectors lets us recover a weight
basis, even on subquotients where the original basis does not descend.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open Module CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k ι α : Type*} [Field k] {D : Datum k ι}
variable {X : FiniteModuleRep k (Specialized D)}

/-- A finite resolution of the identity compatible with the torus and
the integral degrees of all divided powers. -/
structure WeightProjectors (D : Datum k ι) (X : FiniteModuleRep k (Specialized D)) where
  proj : (ι → ℤ) → Module.End k X.V
  orth : ∀ a b, proj a * proj b = if b = a then proj b else 0
  total : ∃ t : Finset (ι → ℤ), (∀ a ∉ t, proj a = 0) ∧ ∑ a ∈ t, proj a = 1
  toral : ∀ a i, X.ρ (specialize D (torus D i)) * proj a = weight (D.param i) (a i) • proj a
  shift : ∀ a s i n, proj (a + displacement D s i n) * (X.ρ (dp D s i n) * proj a) =
    X.ρ (dp D s i n) * proj a

private theorem coord_proj (B : Basis α k X.V) (d : α → ι → ℤ)
    (π : Module.End k X.V) (a : ι → ℤ) (h : ∀ i, π (B i) = if d i = a then B i else 0)
    (x : X.V) (i : α) : B.repr (π x) i = if d i = a then B.repr x i else 0 := by
  let := B.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
  nth_rw 1 [← B.sum_repr x]
  simp only [map_sum, map_smul, h, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · split <;> simp
  · intro j _ hji
    split <;> simp [Ne.symm hji]
  · simp

namespace WeightBasis
variable (p : WeightBasis D X α)

/-- Projection onto all basis vectors with the specified integral weight. -/
def proj (a : ι → ℤ) : Module.End k X.V :=
  p.basis.constr k (fun i => if p.degree i = a then p.basis i else 0)

@[simp] theorem proj_basis (a : ι → ℤ) (i : α) :
    p.proj a (p.basis i) = if p.degree i = a then p.basis i else 0 := by
  rw [proj, Basis.constr_basis]

theorem proj_repr (a : ι → ℤ) (x : X.V) (i : α) :
    p.basis.repr (p.proj a x) i = if p.degree i = a then p.basis.repr x i else 0 :=
  coord_proj (X := X) p.basis p.degree _ _ (p.proj_basis a) x i

/-- Extract the weight-space decomposition from a homogeneous basis. -/
def projectors : WeightProjectors D X where
  proj := p.proj
  orth a b := by
    apply p.basis.ext
    intro i
    by_cases hi : p.degree i = b
    · simp [hi, apply_ite (fun f : Module.End k X.V => f (p.basis i))]
    · split <;> simp [hi]
  total := by
    let := p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 k X.V)
    refine ⟨Finset.univ.image p.degree, fun a ha => ?_, ?_⟩
    · apply p.basis.ext
      intro i
      have h : p.degree i ≠ a := fun e => ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, e⟩)
      simp [h]
    · apply p.basis.ext
      intro i
      rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem (p.degree i)
        (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      · simp
      · exact fun a _ ha => by simp [Ne.symm ha]
  toral a i := by
    apply p.basis.ext
    intro j
    by_cases h : p.degree j = a
    · subst a
      simp [p.toral j i]
    · simp [h]
  shift a s i n := by
    apply p.basis.ext
    intro j
    by_cases h : p.degree j = a
    · subst a
      simp only [Module.End.mul_apply, proj_basis, ite_true]
      apply p.basis.ext_elem
      intro l
      rw [proj_repr]
      split
      · rfl
      · exact (not_ne_iff.mp (mt (p.shift s i n j l) ‹_›)).symm
    · simp [h]

end WeightBasis

namespace WeightProjectors
variable (P : WeightProjectors D X)

theorem apply_of_mem {b : ι → ℤ} {x : X.V} (h : x ∈ LinearMap.range (P.proj b)) (a : ι → ℤ) :
    P.proj a x = if b = a then x else 0 := by
  obtain ⟨x,rfl⟩ := h
  rw [← Module.End.mul_apply, P.orth]
  split <;> rfl

/-- The weight spaces form an internal direct sum. -/
theorem internal : DirectSum.IsInternal (fun a => LinearMap.range (P.proj a)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · rw [iSupIndep_def]
    intro a
    have h : (⨆ b, ⨆ (_ : b ≠ a), LinearMap.range (P.proj b)) ≤ LinearMap.ker (P.proj a) := by
      refine iSup_le fun b => iSup_le fun hb x hx => LinearMap.mem_ker.mpr ?_
      rw [P.apply_of_mem hx, ite_eq_right hb]
    rw [Submodule.disjoint_def]
    intro x hx hy
    have e := LinearMap.mem_ker.mp (h hy)
    rwa [P.apply_of_mem hx, ite_eq_left rfl] at e
  · obtain ⟨t,_,ht⟩ := P.total
    apply top_unique
    intro x _
    have e : ∑ a ∈ t, P.proj a x = x := by rw [← LinearMap.sum_apply, ht, Module.End.one_apply]
    rw [← e]
    exact Submodule.sum_mem _ (fun a _ => Submodule.mem_iSup_of_mem a ⟨x,rfl⟩)

/-- Indices formed by choosing a basis in each weight space. -/
abbrev Index := Σ a, Fin (finrank k (LinearMap.range (P.proj a)))

def basis : Basis P.Index k X.V :=
  P.internal.collectedBasis (fun _ => Module.finBasis k _)

theorem proj_basis (a : ι → ℤ) (j : P.Index) :
    P.proj a (P.basis j) = if j.1 = a then P.basis j else 0 :=
  P.apply_of_mem (P.internal.collectedBasis_mem (fun _ => Module.finBasis k _) j) a

/-- Recover a homogeneous basis without assuming semisimplicity of the module. -/
def toBasis : WeightBasis D X P.Index where
  basis := P.basis
  degree := Sigma.fst
  toral j i := by
    simpa only [Module.End.mul_apply, proj_basis, ite_true, LinearMap.smul_apply] using
      LinearMap.congr_fun (P.toral j.1 i) (P.basis j)
  shift s i n j l h := by
    have e := LinearMap.congr_fun (P.shift j.1 s i n) (P.basis j)
    simp only [Module.End.mul_apply, proj_basis, ite_true] at e
    by_contra hn
    have c := coord_proj (X := X) P.basis Sigma.fst _ _ (P.proj_basis (j.1 + displacement D s i n))
      (X.ρ (dp D s i n) (P.basis j)) l
    rw [e, ite_eq_right hn] at c
    exact h c

@[simp] theorem toBasis_proj (a : ι → ℤ) : P.toBasis.proj a = P.proj a := by
  apply P.toBasis.basis.ext
  intro i
  rw [WeightBasis.proj_basis]
  exact (P.proj_basis a i).symm

end WeightProjectors
end CatLib.QuantumGroup.Lusztig
