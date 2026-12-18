/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:21:25 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Dynkin
public import CatLib.LinearAlgebra.KroneckerCosine
public import CatLib.NumberTheory.KroneckerWeber
public import CatLib.FusionRing.Dimension.FPDimIntegrality

/-! # Abelian fields of graph indices -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Filter IntermediateField Polynomial SpectralOutliers
open scoped IntermediateField
universe u
variable (G : RootedGraph.{u})

/-- The complex spectrum is the zero set of a monic integral polynomial. -/
theorem polynomial : ∃ p : ℤ[X], p.Monic ∧
    ∀ z : ℂ, z ∈ spectrum ℂ (G.adj.map Complex.ofReal) ↔ aeval z p = 0 := by
  choose n hn using G.nat
  let A : Matrix G.V G.V ℤ := Matrix.of fun i j => n i j
  have e : G.adj.map Complex.ofReal = A.map (Int.castRingHom ℂ) := by
    ext i j
    simp [A,hn]
  rw [e]
  exact ⟨_,A.charpoly_monic,PositiveBasis.spectrum_integer_matrix A⟩

theorem perron_mem : (G.perron.r : ℂ) ∈ spectrum ℂ (G.adj.map Complex.ofReal) := by
  apply (mem_spectrum_iff_mulVec_eigen _ _).mpr
  refine ⟨fun i => (G.perron.v i : ℂ),?_,?_⟩
  · intro e
    exact G.perron_ne (funext fun i => Complex.ofReal_eq_zero.mp (congrFun e i))
  · ext i : 1
    simpa only [mulVec,dotProduct,Complex.ofReal_sum,Complex.ofReal_mul,
      Pi.smul_apply,smul_eq_mul,Matrix.map_apply] using
      congrArg Complex.ofReal (congrFun G.perron.eigen i)

theorem integral : IsIntegral ℤ G.index := by
  obtain ⟨p,hp,roots⟩ := G.polynomial
  exact (show IsIntegral ℤ (G.perron.r : ℂ) from ⟨p,hp,(roots _).mp G.perron_mem⟩).pow 2

theorem cyclotomic_iff : IsCyclotomicInteger G.index ↔ IsAbelianGalois ℚ ℚ⟮G.index⟯ := by
  refine ⟨fun h => h.norm_integer_and_abelian.2,fun h => ?_⟩
  let := adjoin.finiteDimensional (G.integral.tower_top (A := ℚ))
  exact isCyclotomicInteger_iff_integral_and_field.mpr
    ⟨G.integral,rationalKroneckerWeber _ h⟩

theorem small (le : G.perron.r ≤ 2) (z : ℂ)
    (hz : z ∈ spectrum ℂ (G.adj.map Complex.ofReal)) :
    ∃ q : ℂ, IsOfFinOrder q ∧ z = q + q⁻¹ := by
  obtain ⟨p,hp,roots⟩ := G.polynomial
  apply kronecker_interval p hp ((roots _).mp hz)
  intro w hw
  obtain ⟨v,nv,e⟩ := (mem_spectrum_iff_mulVec_eigen _ _).mp ((roots _).mpr hw)
  obtain ⟨_,_,_,r⟩ := real_vector G.symm nv e
  have b := (G.perron.dominates _ _ nv e).trans le
  rw [← r,Complex.norm_real,Real.norm_eq_abs,abs_le] at b
  exact ⟨_,b.1,b.2,r.symm⟩

/-- Calegari–Morrison–Snyder, Theorem 1.0.6, without a computable cutoff.
The number n counts added edges. -/
theorem abelian_alternative : ∀ᶠ n in atTop,
    let T := G.tail n
    (IsAD T ∧ ∀ z ∈ spectrum ℂ (T.adj.map Complex.ofReal),
      ∃ q : ℂ, IsOfFinOrder q ∧ z = q + q⁻¹) ∨
    (2 < T.perron.r ∧ ¬ IsAbelianGalois ℚ ℚ⟮T.index⟯) := by
  by_cases h : ∃ k, 2 < (G.tail k).perron.r
  · obtain ⟨k,hk⟩ := h
    filter_upwards [eventually_ge_atTop k,G.eventually_noncyclotomic k hk] with n hn e
    exact .inr ⟨hk.trans_le (G.strictMono.monotone hn),fun i => e ((G.tail n).cyclotomic_iff.mpr i)⟩
  filter_upwards [G.dichotomy] with n hn
  have le := le_of_not_gt (fun gt => h ⟨n,gt⟩)
  exact .inl ⟨hn.resolve_right (fun p => le.not_gt p.1),(G.tail n).small le⟩

end CatLib.RootedGraph
