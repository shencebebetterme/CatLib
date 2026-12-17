/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:33:27 +08:00
-/
module

public import CatLib.ConformalBlocks.LogarithmicResidues
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! # Winding numbers and logarithmic residues in a normal-crossing chart -/

@[expose] public section

namespace CatLib.ConformalBlocks

/-- Taking coordinate loops identifies the fundamental group of a product with
the product of the fundamental groups. The inverse assembles the paths pointwise. -/
noncomputable def fundamentalGroupPi {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, X i) : FundamentalGroup ((i : ι) → X i) x ≃* ((i : ι) → FundamentalGroup (X i) (x i)) where
  toFun p i := FundamentalGroup.fromPath (Path.Homotopic.proj i p.toPath)
  invFun p := FundamentalGroup.fromPath (Path.Homotopic.pi fun i ↦ (p i).toPath)
  left_inv p := congrArg FundamentalGroup.fromPath (Path.Homotopic.pi_proj p.toPath)
  right_inv p := funext fun i ↦ congrArg FundamentalGroup.fromPath (Path.Homotopic.proj_pi i (fun j ↦ (p j).toPath))
  map_mul' p q := by
    funext i
    exact (FundamentalGroup.map (⟨fun z : (j : _) → X j ↦ z i, continuous_apply i⟩) x).map_mul p q

/-- On the product of circles in a punctured polydisk the coordinate winding
numbers give one independent integer for every branch of the divisor. -/
noncomputable def torusWinding (ι : Type*) (x : ι → AddCircle (1 : ℝ)) :
    FundamentalGroup (ι → AddCircle (1 : ℝ)) x ≃* (ι → Multiplicative ℤ) :=
  (fundamentalGroupPi (fun _ : ι ↦ AddCircle (1 : ℝ)) x).trans
    (MulEquiv.piCongrRight fun i ↦ AddCircle.windingNumberIso (x i))

/-- The representative of a residue modulo integers in the strip `0 ≤ re z < 1`. -/
noncomputable def stripResidue (z : ℂ) : ℂ := z - (⌊z.re⌋ : ℤ)

/-- Integral changes of logarithmic lattice do not change the strip representative. -/
theorem stripResidue_add_int (z : ℂ) (n : ℤ) : stripResidue (z + n) = stripResidue z := by
  simp [stripResidue, Int.floor_add_intCast]

/-- The transformed residue lies in the half-open fundamental strip. -/
theorem stripResidue_re (z : ℂ) : 0 ≤ (stripResidue z).re ∧ (stripResidue z).re < 1 := by
  simp only [stripResidue, Complex.sub_re, Complex.intCast_re]
  constructor
  · linarith [Int.floor_le z.re]
  · linarith [Int.lt_floor_add_one z.re]

/-- A diagonal logarithmic system admits an explicit gauge with nonresonant
residues. On the log cover the gauge factor is the integral monomial
`exp(⌊re z⌋ w)`, which is single-valued on the punctured disk. -/
theorem stripResidue_gauge (z w : ℂ) :
    Complex.exp ((⌊z.re⌋ : ℤ) * w) * Complex.exp (-z * w) =
      Complex.exp (-stripResidue z * w) := by
  rw [← Complex.exp_add]
  congr 1
  unfold stripResidue
  ring

/-- Distinct residues in the strip never differ by a nonzero integer. -/
theorem stripResidue_nonresonant (a b : ℂ) (n : ℤ) (hn : n ≠ 0) :
    stripResidue a - stripResidue b ≠ (n : ℂ) := by
  intro h
  have hr := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.intCast_re] at hr
  obtain ⟨ha, ha'⟩ := stripResidue_re a
  obtain ⟨hb, hb'⟩ := stripResidue_re b
  have hlo : -1 < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
  have hhi : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

/-- On the logarithmic cover a constant family of mutually commuting matrix
residues has one deck factor per puncture. A circuit in branch `j` multiplies
the simultaneous solution by `exp(-2πi Aⱼ)`. -/
theorem commutingResidues_turn {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
    (A : ι → Matrix n n ℂ) (hc : ∀ i j, Commute (A i) (A j)) (w : ι → ℂ) (j : ι) :
    NormedSpace.exp (∑ i, -(w i + (if i = j then (2 * Real.pi * Complex.I : ℂ) else 0)) • A i) =
      NormedSpace.exp (-(2 * Real.pi * Complex.I : ℂ) • A j) *
        NormedSpace.exp (∑ i, -w i • A i) := by
  classical
  have hsum : (∑ i, -(w i + (if i = j then (2 * Real.pi * Complex.I : ℂ) else 0)) • A i) =
      -(2 * Real.pi * Complex.I : ℂ) • A j + ∑ i, -w i • A i := by
    simp_rw [neg_add, add_smul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    rw [Finset.sum_eq_single j (fun i _ h ↦ by simp [h]) (by simp)]
    simp
  rw [hsum, Matrix.exp_add_of_commute]
  apply Commute.sum_right
  intro i _
  exact ((hc j i).smul_left _).smul_right _

/-- The two normal circuits of a constant transverse logarithmic system commute. -/
theorem commutingResidues_turn_commute {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (h : Commute A B) :
    Commute (NormedSpace.exp (-(2 * Real.pi * Complex.I : ℂ) • A))
      (NormedSpace.exp (-(2 * Real.pi * Complex.I : ℂ) • B)) :=
  ((h.smul_left _).smul_right _).exp

/-- Monodromy on the finite collection of normalized boundary summands. -/
noncomputable def boundarySummandMonodromy {ι : Type*} (W : ι → Type*) [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] (Δ : ι → ℂ) : Module.End ℂ ((i : ι) → W i) :=
  LinearMap.pi fun i ↦ Complex.exp (-(2 * Real.pi * Complex.I) * Δ i) • LinearMap.proj i

/-- On the normalized model the indicated eigenspaces span, even if several
different labels have the same conformal twist. -/
theorem boundarySummandMonodromy_eigenspaces {ι : Type*} [Fintype ι]
    (W : ι → Type*) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (Δ : ι → ℂ) :
    (⨆ i, (boundarySummandMonodromy W Δ).eigenspace
      (Complex.exp (-(2 * Real.pi * Complex.I) * Δ i))) = ⊤ := by
  classical
  apply top_unique
  intro w _
  have hw : (∑ i, Pi.single i (w i)) = w := by ext i; simp
  rw [← hw]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.mem_iSup_of_mem i
  apply Module.End.mem_eigenspace_iff.mpr
  ext j
  by_cases h : i = j
  · subst j; simp [boundarySummandMonodromy]
  · simp [boundarySummandMonodromy, Pi.single_eq_of_ne (Ne.symm h)]

end CatLib.ConformalBlocks
