/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:56:26 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierGauge

/-! # Canonical normalization and invariance of the fusion basis

Proposition 2.16 and Theorem 2.17 of Liu, Palcoux and Wu in
function coordinates. Normalization removes the two scale factors.
The basis is invariant even with the labels fixed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FourierPair
open FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [Algebra ℂ A]
  [StarRing A] [StarModule ℂ A] (P : FourierPair I A)

def unitMass : ℝ := (P.integral (point P.unit)).re

theorem unitMass_cast : (P.unitMass : ℂ) = P.integral (point P.unit) := by
  apply Complex.ext
  · rfl
  · exact (Complex.nonneg_iff.mp (P.point_mass P.unit).le).2

theorem unitMass_pos : 0 < P.unitMass :=
  Complex.zero_lt_real.mp (by rw [P.unitMass_cast]; exact P.point_mass _)

/-- The rescaling with factors `δ`, `d(p₁)⁻¹` and `(δ² d(p₁))⁻¹`. -/
def normalize : FourierPair I A :=
  P.rescale P.scale_pos (inv_pos.mpr P.unitMass_pos)
    (inv_pos.mpr (mul_pos (pow_pos P.scale_pos 2) P.unitMass_pos))
    (by have := P.scale_pos; have := P.unitMass_pos; field_simp)

theorem normalize_fourier (f : I → ℂ) : P.normalize.fourier f = (P.scale : ℂ) • P.fourier f :=
  rfl

theorem normalize_dimension : P.normalize.dimension = P.dimension :=
  P.rescale_dimension _ _ _ _

theorem normalize_jones : P.normalize.fourier.symm 1 = point P.normalize.unit := by
  rw [P.normalize.jones,show P.normalize.scale = P.scale / P.scale from rfl,
    div_self P.scale_pos.ne',Complex.ofReal_one,one_smul]

theorem normalize_mass : P.normalize.integral (point P.normalize.unit) = 1 := by
  change ((P.unitMass⁻¹ : ℝ) : ℂ) * P.integral (point P.unit) = 1
  rw [Complex.ofReal_inv,P.unitMass_cast,inv_mul_cancel₀ (P.point_mass _).ne']

def canonical : FusionBialgebra I A where
  fourier := P.normalize.fourier
  integral := P.normalize.integral
  trace := P.normalize.trace
  integral_positive := P.normalize.integral_positive
  trace_positive := P.normalize.trace_positive
  plancherel := P.normalize.plancherel
  schur := P.normalize.schur
  dual := P.normalize.dual
  dual_involutive := P.normalize.partner_involutive
  conjugation := P.normalize.conjugation
  unit := P.normalize.unit
  jones i := by rw [P.normalize_jones,point_apply]
  normalized := by rw [P.normalize_jones,P.normalize_mass]

theorem canonical_mass : P.canonical.integral 1 = P.dimension := by
  rw [← P.normalize_dimension,dimension,P.normalize_mass,div_one]
  rfl

def fusionBasis := P.canonical.fusionBasis

theorem basis_ray (i : I) : ∃ r : ℝ, 0 < r ∧
    P.fourier.symm (P.fusionBasis.basis i) = (r : ℂ) • point i := by
  refine ⟨(P.canonical.weight i)⁻¹ * P.scale,
    mul_pos (inv_pos.mpr (P.canonical.weight_pos i)) P.scale_pos,?_⟩
  change P.fourier.symm (P.canonical.atomBasis i) = _
  rw [P.canonical.atomBasis_apply,atom]
  change P.fourier.symm (_ • P.normalize.fourier _) = _
  rw [P.normalize_fourier,map_smul,map_smul,LinearEquiv.symm_apply_apply,
    smul_smul,Complex.ofReal_mul,Complex.ofReal_inv]

/-- Uniqueness on positive multiples of minimal projections. -/
theorem unique_basis (B : FusionAlgebraBasis J A)
    (h : ∀ j, ∃ (i : I) (r : ℝ), 0 < r ∧ P.fourier.symm (B.basis j) = (r : ℂ) • point i) :
    ∃! e : J ≃ I, ∀ j, B.basis j = P.fusionBasis.basis (e j) := by
  change ∃! e : J ≃ I, ∀ j, B.basis j = P.canonical.atomBasis (e j)
  simp_rw [P.canonical.atomBasis_apply]
  apply P.canonical.unique_basis B
  intro j
  obtain ⟨i,r,p,e⟩ := h j
  refine ⟨i,P.scale⁻¹ * r,mul_pos (inv_pos.mpr P.scale_pos) p,?_⟩
  change (P.scale : ℂ)⁻¹ • P.fourier.symm (B.basis j) = _
  rw [e,smul_smul,Complex.ofReal_mul,Complex.ofReal_inv]

theorem unique_labeled (B : FusionAlgebraBasis I A)
    (h : ∀ i, ∃ r : ℝ, 0 < r ∧ P.fourier.symm (B.basis i) = (r : ℂ) • point i) :
    B.basis = P.fusionBasis.basis := by
  obtain ⟨e,he,_⟩ := P.unique_basis B fun i => ⟨i,h i⟩
  apply DFunLike.ext
  intro i
  obtain ⟨r,p,u⟩ := h i
  obtain ⟨s,_,v⟩ := P.basis_ray (e i)
  rw [he,v] at u
  have t : e i = i := by
    by_contra n
    have t := congrFun u i
    simp [point_apply,Ne.symm n] at t
    exact (Complex.ofReal_ne_zero.mpr p.ne') t.symm
  rw [he,t]

theorem gauge_basis {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    (P.gauge hb hc).fusionBasis.basis = P.fusionBasis.basis := by
  apply P.unique_labeled
  intro i
  obtain ⟨r,p,e⟩ := (P.gauge hb hc).basis_ray i
  let a := Real.sqrt (b/c)
  have ha : 0 < a := Real.sqrt_pos.mpr (div_pos hb hc)
  refine ⟨a*r,mul_pos ha p,?_⟩
  change (a : ℂ)⁻¹ • P.fourier.symm _ = _ at e
  rw [Complex.ofReal_mul,← smul_smul,← e,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]

end CatLib.FourierPair
