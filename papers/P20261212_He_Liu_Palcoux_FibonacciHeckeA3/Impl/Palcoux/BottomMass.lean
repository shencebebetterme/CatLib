/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Mass
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Last

/-! # Restricting the moment equations to the last two types -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Modal
open scoped Classical goldenRatio ComplexConjugate
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
variable {L : Type*} [Fintype L] (d : Modal L)
local notation "r" => (2*(φ : ℂ)-1)

theorem bottom_kind (i : L) : d.kind i = 10 ↔ (60*d.q i)^2 = 80 := by
  rw [d.q_eq,d.kx,d.ky]
  have sq : r ^ 2 = 5 := by linear_combination 4 * phi_sq
  constructor
  · intro hi
    rw [hi,show K.x 10 = 0 from rfl,show K.y 10 = 4 from rfl]
    simp only [Int.cast_zero,Int.cast_ofNat]
    linear_combination 16 * sq
  intro h
  obtain ⟨σ,move⟩ := conjugate_phi
  have b := congrArg σ h
  simp only [map_pow,map_mul,map_add,map_intCast,map_ofNat,map_sub,map_one,move] at b
  have c : (K.x (d.kind i) : ℂ)^2 + 5 * (K.y (d.kind i) : ℂ)^2 = 80 := by
    linear_combination (h + b)/2 - (K.y (d.kind i) : ℂ)^2 * sq
  exact (show ∀ k, K.x k ^ 2 + 5 * K.y k ^ 2 = 80 → k = 10 by decide +kernel)
    (d.kind i) (by exact_mod_cast c)

theorem bottom_gal (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ∃ π : Equiv.Perm ↥(d.fiber 10), ∀ i : ↥(d.fiber 10), σ (σ (d.t i)) = d.t (π i) := by
  obtain ⟨π,ε,sg,sym,tw⟩ := d.gal σ.toRingEquiv
  have iff (i : L) : i ∈ d.fiber 10 ↔ π i ∈ d.fiber 10 := by
    have eq : σ ((60 * d.q i) ^ 2) = (60 * d.q (π i)) ^ 2 := by
      rw [map_pow,map_mul,map_ofNat]
      change (60 * σ.toRingEquiv (d.S d.u i))^2 = _
      rw [sym]
      rcases sg i with h|h <;> simp [h,Data.q]
    rw [d.fiber_iff,d.fiber_iff,d.bottom_kind,d.bottom_kind,← eq,← map_ofNat σ 80,σ.injective.eq_iff, map_ofNat]
  exact ⟨π.subtypeEquiv iff, fun i => tw i⟩

def bottomPhase (n : ℕ) := d.phase 10 n + 9 * d.phase 11 n
def nu (n : ℕ) := ∑ i, d.q i * (d.r i 1 : ℂ) * d.t i ^ n

theorem nu_eq (null : ∀ k : Kind, 12 ≤ k → d.count k = 0) (n : ℕ)
    (a : d.phase 6 n = d.phase 7 n) (b : d.phase 8 n = d.phase 9 n)
    (c : d.phase 6 n + d.phase 8 n = 0) :
    60 * d.nu n = 60 + 8*r + 15*d.phase 5 n + 16*r*d.phase 8 n + 4*r*d.bottomPhase n := by
  let f (k : Kind) := ((K.x k : ℂ) + K.y k * r) * (K.v k : ℂ)
  have eq : 60 * d.nu n = ∑ k : Kind, f k * d.phase k n := by
    rw [← d.fiber_sum_phase,nu,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change 60 * (d.q i * (d.v i : ℂ) * d.t i ^ n) = _
    rw [← mul_assoc,← mul_assoc,d.q_eq,d.kx,d.ky,d.kv]
  obtain ⟨_,p1,p2,p3,_⟩ := d.phase_primary n
  have z (k : Kind) (hk : 12 ≤ k) : d.phase k n = 0 := d.phase_zero (null k hk) n
  rw [eq,bottomPhase]
  norm_num only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ]
  norm_num [f,K.x,K.y,K.b,K.c,K.v,K.z,K.p,K.h,p1,p2,p3,z 12 (by decide),z 13 (by decide),
    z 14 (by decide),z 15 (by decide),z 16 (by decide),z 17 (by decide),← a,← b]
  rw [eq_neg_of_add_eq_zero_left c]
  ring

theorem phase_bound (k : Kind) (n : ℕ) : ‖d.phase k n‖ ≤ (d.count k : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow,d.t_norm,count]

theorem bottom_bound (c : d.count 10 + 9*d.count 11 = 10) (n : ℕ) :
    ‖d.bottomPhase n‖ ≤ 10 := by
  have len : (d.count 10 : ℝ) + 9*d.count 11 = 10 := by exact_mod_cast c
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  norm_num
  linarith [d.phase_bound 10 n,d.phase_bound 11 n]

theorem no_g (c : d.count 10 + 9*d.count 11 = 10)
    (m : d.bottomPhase 1 = -r) : d.count 11 = 0 := by
  by_contra h
  have k : (d.fiber 11).card = 1 := by change d.count 11 = 1; omega
  have one : ‖d.phase 11 1‖ = 1 := by
    obtain ⟨i,hi⟩ := Finset.card_eq_one.mp k
    simp [phase,hi,d.t_norm]
  have k' : (d.count 10 : ℝ) = 1 := by exact_mod_cast (show d.count 10 = 1 by omega)
  have tri := norm_sub_le (d.bottomPhase 1) (d.phase 10 1)
  rw [show d.bottomPhase 1 - d.phase 10 1 = 9*d.phase 11 1 by unfold bottomPhase; ring,
    norm_mul,one,m,mul_one,norm_neg] at tri
  have rr : ‖r‖ = 2*φ-1 := by
    rw [show r = ((2*φ-1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [Real.one_lt_goldenRatio])]
  rw [rr] at tri
  norm_num only [Complex.norm_ofNat] at tri
  linarith [Real.goldenRatio_lt_two,d.phase_bound 10 1]

end CatLib.MoritaClassification.Palcoux.Modal
