/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Groups
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Braid

/-! # Identifying the two remaining columns separately

The normalized difference is integral and has an even entry at label
nine. The moment argument therefore identifies it on every twist group.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
namespace Modular.Datum
open Moments

variable (a : Datum)

def d : Vec := fun i => (a.delta i).re

theorem coe_d (i : Label) : (a.d i : ℂ) = a.delta i := by
  obtain ⟨n,h⟩ := a.delta_int i
  simp [d,h]

theorem norm (j k : Label) (z : ℝ) (hj : a.t j = 1) (hk : a.t k = 1)
    (f : Vec) (cf : ∀ i, (f i : ℂ) =
      (15 / (2 * (φ : ℂ) - 1)) * (a.S i j - a.S i k))
    (fi : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i, σ (f i : ℂ) = f i)
    (val : (z : ℂ) = 45 * ((if (9 : Label) = j then 1 else 0) -
      (if (9 : Label) = k then 1 else 0) - (if (10 : Label) = j then 1 else 0) +
      (if (10 : Label) = k then 1 else 0) : ℂ)) :
    Test band (a.d*f) z (part band (a.d*f) 0) (8 * (3 * (a.d j - a.d k))) := by
  obtain ⟨r,t⟩ := a.cross j k hj hk
  apply test a _ (3 * (a.d j - a.d k)) _ _ _ _ rfl
  · simp only [Pi.mul_apply,Complex.ofReal_mul,a.coe_d,cf,val]
    exact r
  · simp only [Pi.mul_apply,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,a.coe_d,cf]
    exact t
  · intro σ i
    rw [Pi.mul_apply,Complex.ofReal_mul,a.coe_d,map_mul,a.delta_fixed,fi σ i]
  · intro σ
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_ofNat,a.coe_d,
      map_mul,map_sub,map_ofNat,a.delta_fixed]

theorem difference (h2 : a.Column 2) (h3 : a.Column 3) (h4 : a.Column 4)
    (sm : ∀ i, 60 * (a.S i 9 + a.S i 10) = col 5 i + col 6 i) :
    ∀ i, a.delta i = (goal i : ℂ) := by
  obtain ⟨s0,s1,s2,s3,s4⟩ := a.root_entries h2 h3 h4
  have s : a.d 0 = -1 ∧ a.d 1 = 1 ∧ a.d 2 = 0 ∧ a.d 3 = 0 ∧ a.d 4 = 0 ∧
      a.d 10 = -a.d 9 := by
    simp [d,s0,s1,s2,s3,s4,a.delta_ten sm]
  obtain ⟨s0,s1,s2,s3,s4,s10⟩ := s
  have even : ∃ b : ℤ, a.d 9 = 2 * b := by
    obtain ⟨b,hb⟩ := a.even sm
    exact ⟨b,Complex.ofReal_injective (by simpa only [a.coe_d,Complex.ofReal_mul,
      Complex.ofReal_ofNat,Complex.ofReal_intCast] using hb)⟩
  have A := a.norm 9 10 90 ((a.twist_one 9).mpr rfl) ((a.twist_one 10).mpr rfl)
    a.d a.coe_d (fun σ i => by rw [a.coe_d,a.delta_fixed]) (by norm_num)
  have B := a.norm 0 1 0 ((a.twist_one 0).mpr rfl) ((a.twist_one 1).mpr rfl) v
    (fun i => by rw [a.scaled_vac];simp [v]) (fun σ i => by simp [v]) (by norm_num)
  have r₁ : part band (a.d*a.d) 0 = 2+2*(a.d 9)^2 := by
    rw [root_part]
    simp only [Pi.mul_apply,s0,s1,s2,s3,s4,s10]
    ring
  have r₂ : part band (a.d*v) 0 = 4-2*a.d 9 := by
    rw [root_part]
    norm_num [s0,s1,s2,s3,s4,s10,v,vac]
    ring
  rw [r₁,s10,show 8 * (3 * (a.d 9 - -a.d 9)) = 48 * a.d 9 by ring] at A
  rw [r₂,s0,s1,show 8 * (3 * ((-1 : ℝ) - 1)) = -48 by norm_num] at B
  have e := identify a.d s0 s1 s2 s3 s4 s10 (chamber dims even A B)
  intro i
  rw [← a.coe_d,e,Complex.ofReal_intCast]

end Modular.Datum
end CatLib.MoritaClassification
