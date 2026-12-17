/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:05:40 +08:00
-/
module

public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MvPolynomial

/-! # The complex regular locus -/

@[expose] public section
namespace CatLib.LieTheory

open Set
open scoped Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing

/-- The nonvanishing locus of a complex polynomial is open, dense, and path connected
as soon as one of its values is nonzero. Along each complex line only finitely many
points need to be avoided. -/
theorem polynomial_nonvanishing_locus {ι : Type*} (p : MvPolynomial ι ℂ)
    (x : ι → ℂ) (hx : MvPolynomial.eval x p ≠ 0) :
    IsOpen {v | MvPolynomial.eval v p ≠ 0} ∧ Dense {v | MvPolynomial.eval v p ≠ 0} ∧
      IsPathConnected {v | MvPolynomial.eval v p ≠ 0} := by
  classical
  let S := {v | MvPolynomial.eval v p ≠ 0}
  let f (y : ι → ℂ) (t : ℂ) (i : ι) := x i + t * (y i - x i)
  have f0 (y) : f y 0 = x := by ext; simp [f]
  have f1 (y) : f y 1 = y := by ext; simp [f]
  have hc (y) : Continuous (f y) := by dsimp [f]; fun_prop
  have finite (y) : {t : ℂ | f y t ∉ S}.Finite := by
    let q := MvPolynomial.eval₂ Polynomial.C
      (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p
    have he (t : ℂ) : q.eval t = MvPolynomial.eval (f y t) p := by
      unfold q
      rw [MvPolynomial.polynomial_eval_eval₂]
      have hh : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by ext a; simp
      rw [hh]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rfl
    have hq : q ≠ 0 := by
      intro h
      have h0 := he 0
      rw [h, Polynomial.eval_zero, f0] at h0
      exact hx h0.symm
    convert Polynomial.finite_setOfPred_isRoot hq using 1
    ext t
    simp [S, Polynomial.IsRoot, he]
  have maps (y) : MapsTo (f y) {t : ℂ | f y t ∉ S}ᶜ S := by simp [MapsTo]
  refine ⟨isOpen_ne_fun p.continuous_eval continuous_const, ?_, x, hx, ?_⟩
  · intro y
    have h := mem_closure_image (hc y).continuousAt ((finite y).countable.dense_compl ℝ (1 : ℂ))
    rw [f1] at h
    exact closure_mono (maps y).image_subset h
  · intro y hy
    have pc := (finite y).countable.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])
    have h := pc.joinedIn 0 (by simpa [f0, S] using hx) 1 (by simpa [f1, S] using hy)
    simpa [f0, f1] using (h.map (hc y).continuousOn).mono (maps y).image_subset

/-- In a finite-dimensional complex Lie algebra the regular elements form an open,
dense and path connected set (Kirillov 6.51). -/
theorem regularLocus_topology (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [T2Space L] [ContinuousSMul ℂ L] [FiniteDimensional ℂ L] :
    IsOpen {x : L | LieAlgebra.IsRegular ℂ x} ∧ Dense {x : L | LieAlgebra.IsRegular ℂ x} ∧
      IsPathConnected {x : L | LieAlgebra.IsRegular ℂ x} := by
  classical
  let b := Module.finBasis ℂ L
  let e := b.equivFunL.toHomeomorph
  let p := (LinearMap.polyCharpoly (LieAlgebra.ad ℂ L).toLinearMap b).coeff (LieAlgebra.rank ℂ L)
  have iff' (x : L) : LieAlgebra.IsRegular ℂ x ↔ MvPolynomial.eval (e x) p ≠ 0 :=
    LieAlgebra.isRegular_iff_coeff_polyCharpoly_rank_ne_zero ℂ b x
  obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular ℂ L
  obtain ⟨ho, hd, hc⟩ := polynomial_nonvanishing_locus p (e x) ((iff' x).mp hx)
  rw [show {x : L | LieAlgebra.IsRegular ℂ x} = e ⁻¹' {v | MvPolynomial.eval v p ≠ 0} from
    Set.ext fun x => iff' x]
  exact ⟨ho.preimage e.continuous, hd.preimage e.isOpenMap, e.isPathConnected_preimage.mpr hc⟩

end CatLib.LieTheory
