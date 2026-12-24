/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:55:31 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierPair

/-! # Gauge changes of fusion bialgebras

Liu, Palcoux and Wu, Proposition 2.16 and Remark 2.19. We allow the
two traces to scale independently and track the resulting Fourier
transform, Jones coefficient and dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

theorem IsPositiveTrace.scale {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
    {a : ℝ} (ha : 0 < a) : IsPositiveTrace ((a : ℂ) • t) := by
  refine ⟨fun x y => by simp only [LinearMap.smul_apply,ht.1 x y],fun x => ?_,fun x hx => ?_⟩
  · rw [LinearMap.smul_apply,LinearMap.smul_apply,ht.2.1,star_smul,
      Complex.star_def,Complex.conj_ofReal]
  · obtain ⟨r,p,e⟩ := ht.2.2 x hx
    refine ⟨a*r,mul_pos ha p,?_⟩
    rw [LinearMap.smul_apply,e,smul_eq_mul,Complex.ofReal_mul]

namespace FourierPair
variable (P : FourierPair I A) {a b c : ℝ}

def scaledFourier (ha : 0 < a) : (I → ℂ) ≃ₗ[ℂ] A where
  toFun f := (a : ℂ) • P.fourier f
  invFun x := (a : ℂ)⁻¹ • P.fourier.symm x
  map_add' _ _ := by rw [map_add,smul_add]
  map_smul' _ _ := by rw [map_smul,smul_comm]; rfl
  left_inv f := by
    dsimp only
    rw [map_smul,LinearEquiv.symm_apply_apply,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  right_inv x := by
    dsimp only
    rw [map_smul,LinearEquiv.apply_symm_apply,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]

theorem scaled_conj (ha : 0 < a) (f : I → ℂ) :
    (P.scaledFourier ha).symm (star (P.scaledFourier ha f)) = P.conj f := by
  change (a : ℂ)⁻¹ • P.fourier.symm (star ((a : ℂ) • P.fourier f)) = _
  rw [star_smul,Complex.star_def,Complex.conj_ofReal,map_smul,
    inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
  rfl

/-- Simultaneous rescaling with the Plancherel factor displayed. -/
def rescale (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : a^2*c = b) : FourierPair I A where
  fourier := P.scaledFourier ha
  integral := (b : ℂ) • P.integral
  trace := (c : ℂ) • P.trace
  integral_positive := P.integral_positive.scale hb
  trace_positive := P.trace_positive.scale hc
  plancherel f g := by
    change (c : ℂ) * P.trace (star ((a : ℂ) • P.fourier f) * ((a : ℂ) • P.fourier g)) =
      (b : ℂ) * _
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,smul_mul_assoc,mul_smul_comm,
      map_smul,map_smul,P.plancherel,smul_eq_mul,smul_eq_mul,← e,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  schur f g hf hg := by
    change 0 ≤ (a : ℂ)⁻¹ • P.fourier.symm (((a : ℂ) • P.fourier f) * ((a : ℂ) • P.fourier g))
    rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
      inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]
    intro i
    exact mul_nonneg (Complex.zero_le_real.mpr ha.le) (P.schur f g hf hg i)
  modular f g := by rw [P.scaled_conj,P.scaled_conj,P.scaled_conj,P.conj_mul]
  unit := P.unit
  scale := P.scale / a
  scale_pos := div_pos P.scale_pos ha
  jones := by
    change (a : ℂ)⁻¹ • P.fourier.symm 1 = _
    rw [P.jones,smul_smul,Complex.ofReal_div,div_eq_mul_inv,mul_comm]

theorem rescale_dimension (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (e : a^2*c = b) :
    (P.rescale ha hb hc e).dimension = P.dimension := by
  change (b : ℂ) * _ / ((b : ℂ) * _) = _
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hb.ne')

/-- The two-parameter transformation `(√(b/c) F, b d, c τ)`. -/
def gauge (hb : 0 < b) (hc : 0 < c) : FourierPair I A :=
  P.rescale (Real.sqrt_pos.mpr (div_pos hb hc)) hb hc
    (by rw [Real.sq_sqrt (div_pos hb hc).le,div_mul_cancel₀ _ hc.ne'])

theorem gauge_dimension (hb : 0 < b) (hc : 0 < c) :
    (P.gauge hb hc).dimension = P.dimension :=
  P.rescale_dimension _ _ _ _

end FourierPair
end CatLib
