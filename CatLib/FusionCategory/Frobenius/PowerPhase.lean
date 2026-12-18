/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:59:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerProtection
public import CatLib.FusionCategory.Frobenius.ScaledPhase

/-! # The common phase of prime-power induction columns -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "J" => SimpleClass (Center C)
local notation "R" => restrictionCoeff ℂ (Center.forget C)
local notation "γ" => fusionUniversalGrading ℂ C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)
local notation "rib" => ribbonCenterOfSpherical ℂ p hs
local notation "Z" => twistScalar ℂ (rib)
local notation "q" => generalizedIndicator p (rib) (centerBraidingTwist_induced p)

omit [Fintype J] in
private theorem winding_one_entry (r : I → ℤ) (b : J) :
    (∑ i, (r i : ℂ) * q b i.rep 0 1) = inductionEntry r b * (Z b)⁻¹ := by
  have deg (i : I) : q b i.rep 0 1 = (R i b : ℂ) * (Z b)⁻¹ := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,generalizedIndicator_degree_one,pow_one,
      ← simple_hom_finrank_swap ℂ i.rep b.rep.1]
    rfl
  simp only [deg,inductionEntry,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_assoc]

include hs in
omit [Fintype J] in
private theorem scaled_entry (r : I → ℤ) (b : J) (a : ℂ)
    (h : IsIntegral ℤ ((inductionEntry r b : ℂ) * pivotalDimension ℂ p b.rep.1 / a)) :
    IsIntegral ℤ (D / a * inductionEntry r b) := by
  have nz : pivotalDimension ℂ p b.rep.1 ≠ 0 := by
    let := FusionCategory.ofExisting ℂ (Center C)
    rw [← centerDimension_eq_pivotalDimension p (rib) (centerBraidingTwist_induced p)]
    exact ribbonDimension_ne_zero _ b
  convert h.mul (sphericalClass_divisibility ℂ p hs b.rep) using 1
  by_cases e : a = 0
  · simp [e]
  field_simp

/-- Away from the rows with twist power t, the weighted dimension
divisors force one common phase at every source b, even when its
original multiplicity is nonzero modulo ℓ. -/
theorem power_entry_phase (r : I → ℤ) (b : J) {l : ℕ} (prime : l.Prime) (k : ℕ)
    (t : ℂ) (ht : IsIntegral ℤ t) (a : ℂ) (ld : IsIntegral ℤ (l * D / a))
    (div : ∀ j : J, Z j ^ (l^k-1) ≠ t → IsIntegral ℤ
      ((inductionEntry r j : ℂ) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ (D / a * ((powerEntry r b (l^k) : ℂ) - t^(l^k-1) * inductionEntry r b)) := by
  obtain ⟨n,en⟩ := Nat.exists_eq_succ_of_ne_zero (pow_pos prime.pos k).ne'
  change l ^ k = n + 1 at en
  have ep : l ^ k - 1 = n := by omega
  rw [ep] at div ⊢
  obtain ⟨z,hz,hpow,hT,c,hc,eq⟩ := winding_frobenius_phase p hs r b prime k en.symm
  let T := z * ∑ i, (r i : ℂ) * q b i.rep n 1
  let x := z * t * (Z b)⁻¹
  let Cb := (inductionEntry r b : ℂ)
  let u := D / a
  have il : IsIntegral ℤ (u * l) := by
    unfold u
    rwa [div_mul_eq_mul_div,mul_comm]
  have ix : IsIntegral ℤ x := by
    rw [show x = z * t * (Z b)⁻¹ from rfl,Complex.inv_eq_conj (ribbonTwist_norm_one (rib) b)]
    exact (hz.mul ht).mul ((rotation_twist_integral p hs b).map (starRingEnd ℂ).toIntAlgHom)
  have diff := winding_difference p hs r b n a t ht (by
    simpa only [inductionEntry,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using div)
  rw [winding_one_entry] at diff
  have base : IsIntegral ℤ (u * (T - x * Cb)) := by
    convert diff.mul hz using 1
    unfold T x Cb u
    ring
  have step := scaled_power hT (ix.mul (isIntegral_intCast _)) base (l^k)
  rw [mul_pow] at step
  have cancel : IsIntegral ℤ (u * (x^(l^k) * Cb - t^n * Cb)) := by
    by_cases e : (Z b)^n = t
    · have xp : x^(l^k) = t^n := by
        have nz := centerTwistScalar_ne_zero (rib) b
        unfold x
        rw [en,mul_pow,mul_pow,hpow,inv_pow,pow_succ t,pow_succ (Z b),e]
        have nt := e ▸ pow_ne_zero n nz
        field_simp
      rw [xp,sub_self,mul_zero]
      exact isIntegral_zero
    have h := scaled_entry p hs r b a (div b e)
    convert h.mul ((ix.pow (l^k)).sub (ht.pow n)) using 1
    unfold u Cb
    ring
  have fermat := scaled_fermat prime k il (inductionEntry r b)
  rw [← en] at eq
  change T ^ (l^k) - (powerEntry r b (l^k) : ℂ) = l * c at eq
  have last : IsIntegral ℤ (u * (T ^ (l^k) - (powerEntry r b (l^k) : ℂ))) := by
    rw [eq,← mul_assoc]
    exact il.mul hc
  change IsIntegral ℤ (u * ((powerEntry r b (l^k) : ℂ) - t ^ n * Cb))
  convert ((step.add (fermat.mul (ix.pow (l^k)))).add cancel).sub last using 1
  unfold Cb T
  ring

private theorem conjugate_divisor {x a : ℂ} (real : conj x = x)
    (h : IsIntegral ℤ (x / a)) : IsIntegral ℤ (x / conj a) := by
  have v : IsIntegral ℤ (conj (x / a)) := h.map (starRingEnd ℂ).toIntAlgHom
  rwa [map_div₀,real] at v

theorem paired_power_divisor (r s : I → ℤ) (b d : J) {l : ℕ} (prime : l.Prime) (k : ℕ)
    (t : ℂ) (ht : IsIntegral ℤ t) (unit : t * conj t = 1)
    (a : ℂ) (ld : IsIntegral ℤ (l * D / a))
    (div : ∀ j : J, Z j ^ (l^k-1) ≠ t → ∀ v ∈ ({r,s} : Set (I → ℤ)), IsIntegral ℤ
      ((inductionEntry v j : ℂ) * pivotalDimension ℂ p j.rep.1 / a)) :
    IsIntegral ℤ (((powerEntry r b (l^k) * powerEntry s d (l^k) -
      inductionEntry r b * inductionEntry s d : ℤ) : ℂ) * D / a) := by
  have realD : conj D = D := by simp only [map_sum,map_pow,sphericalDimension_real p hs]
  have one := power_entry_phase p hs r b prime k t ht a ld (fun j hj => div j hj r (by simp))
  have two := power_entry_phase p hs s d prime k t ht (conj a)
    (conjugate_divisor (by rw [map_mul,map_natCast,realD]) ld)
    (fun j hj => conjugate_divisor (by rw [map_mul,map_intCast,sphericalDimension_real p hs])
      (div j hj s (by simp)))
  rw [← realD,← map_div₀] at two
  have pair := scaled_phase_pair (ht.pow (l^k-1))
    (by rw [map_pow,← mul_pow,unit,one_pow]) _ _ _ _ one two
  push_cast
  rw [mul_comm,← div_mul_eq_mul_div]
  exact pair

end CatLib.Frobenius.Tower
