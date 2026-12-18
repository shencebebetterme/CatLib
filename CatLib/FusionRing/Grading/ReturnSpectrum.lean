/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:17:45 +08:00
-/
module

public import CatLib.FusionRing.Grading.ReturnPeriod

/-! # Peripheral spectrum and the gcd of return degrees

The result applies to reducible objects, including those whose powers
generate a proper tensor subcategory.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib.BasedRingData
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    (hu : B.IsUnital) {x : A} (hx : ∀ i, 0 ≤ B.basis.repr x i)
local notation "b" => B.basis
local notation "p" => B.returnPeriod x
local notation "D" => B.fpDim x

include hu hx

theorem peripheral_iff_return (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    (z : ℂ) * (D : ℂ) ∈ B.leftSpectrum x ↔ z ^ (p) = 1 := by
  let d := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  obtain ⟨u,e⟩ := hu
  have un : B.IsUnital := ⟨u,e⟩
  rw [B.mem_leftSpectrum_iff]
  constructor
  · rintro ⟨v,nv,eig⟩
    obtain ⟨j,c,nc,value,step⟩ := B.peripheral_maximum un hx hz v nv eig
    rw [← orderOf_dvd_iff_pow_eq_one,B.dvd_period]
    intro n hn
    rw [B.tau_eq_unit_coord e] at hn
    have diag : B.coeff u j j ≠ 0 := by simp [PositiveBasis.coeff,e]
    have hit := B.mul_coord_ne_zero (B.pow_coords_nonneg hx n) (B.basis_coords_nonneg j)
      (i := u) (j := j) hn (by simp) diag
    have eq := step n _ (B.basis_coords_nonneg j) c rfl value j hit
    have pos : 0 < d ((b) j) := B.fpDim_basis_pos un (B.isTransitive_of_unital un) j
    rw [orderOf_dvd_iff_pow_eq_one]
    apply Units.ext
    change (z : ℂ)^n = 1
    apply mul_right_cancel₀ (norm_pos_iff.mp nc)
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr pos.ne')
    rw [one_mul]
    exact eq.symm.trans value
  · intro h
    obtain ⟨f,phase,edge⟩ := B.return_phase un hx (z := (z : ℂ)) (congrArg Units.val h)
    let g := Complex.ofRealHom.comp d
    let v := (b).constr ℤ (fun i => f i * g ((b) i))
    have base (i) : v ((b) i) = f i * g ((b) i) := (b).constr_basis ℤ _ _
    refine ⟨v, fun hv => ?_, ?_⟩
    · have val := base u
      rw [phase u 0 (by rw [pow_zero,← e]; simp),pow_zero,e,map_one g,one_mul,hv,
        LinearMap.zero_apply] at val
      exact zero_ne_one val
    · have eq : v.comp (LinearMap.mul ℤ A x) = ((z : ℂ) * g x) • v := by
        apply (b).ext
        intro j
        change v (x * (b) j) = (z : ℂ) * g x * v ((b) j)
        rw [base,mul_mul_mul_comm,← map_mul g]
        conv => lhs; rw [← (b).sum_repr (x * (b) j), map_sum]
        conv => rhs; rw [← (b).sum_repr (x * (b) j), map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : (b).repr (x * (b) j) i = 0
        · simp [hi]
        rw [map_smul,base,edge j i hi,map_zsmul]
        simp only [zsmul_eq_mul]
        ring
      exact fun y => DFunLike.congr_fun eq y

theorem index_eq_returnPeriod (pos : 0 < (D)) :
    B.imprimitivityIndex x = (p) := by
  have nz : x ≠ 0 := by intro h; simp [h] at pos
  let : NeZero (p) := ⟨B.returnPeriod_ne_zero hu hx nz⟩
  have nd : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pos.ne'
  let T := {μ : ℂ // μ ∈ B.leftSpectrum x ∧ ‖μ‖ = (D)}
  let f : rootsOfUnity (p) ℂ → T := fun z =>
    ⟨(z.val : ℂ) * (D : ℂ),
      (B.peripheral_iff_return hu hx z.val (Complex.norm_eq_one_of_mem_rootsOfUnity
        z.property)).mpr ((mem_rootsOfUnity _ _).mp z.property),
      by rw [norm_mul, Complex.norm_eq_one_of_mem_rootsOfUnity z.property, one_mul,
           Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos]⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (Units.ext
    (mul_right_cancel₀ nd (congrArg Subtype.val e)))
  have sur : Function.Surjective f := by
    rintro ⟨μ, ev, nm⟩
    have norm : ‖μ / (D : ℂ)‖ = 1 := by
      rw [norm_div, nm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos pos, div_self pos.ne']
    let z := Units.mk0 (μ / (D : ℂ)) (norm_pos_iff.mp (norm.symm ▸ zero_lt_one))
    have e : (z : ℂ) * (D : ℂ) = μ := div_mul_cancel₀ _ nd
    have hz := (B.peripheral_iff_return hu hx z norm).mp (by rw [e]; exact ev)
    exact ⟨⟨z, (mem_rootsOfUnity _ _).mpr hz⟩, Subtype.ext e⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨inj, sur⟩)).symm.trans (Complex.card_rootsOfUnity _)

end CatLib.BasedRingData
