/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Spectrum
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Galois images of distinguished twist-one labels

The quadratic translate of the vacuum column is the column at label
one. Every automorphism fixes the column at label two, since its
normalized dimension is rational and unique among twist-one labels.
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
namespace Modular

theorem col_eq (j : Fin 7) (i : Label) :
    col j i = (scaledSKey i j).1 + (scaledSKey i j).2 * (φ : ℂ) := by
  simp only [col,scaledS,Complex.ofReal_add,Complex.ofReal_intCast,Complex.ofReal_mul]

theorem vacuum_key (i : Label) (a b : ℤ)
    (h : col 0 i = (a : ℂ) + b * (φ : ℂ)) : scaledSKey i 0 = (a,b) := by
  have e : (scaledS i 0 : ℝ) = a + b * φ := by
    apply Complex.ofReal_injective
    simpa only [col,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast] using h
  exact Prod.ext (GoldenRatio.coeff e).1 (GoldenRatio.coeff e).2

theorem vacuum_unique (i : Label) (h : twistExponent i = 0) (j : Fin 7) {s : ℂ}
    (sign : s = 1 ∨ s = -1) (e : col 0 (twistOne j) = s * col 0 i) :
    s = 1 ∧ i = twistOne j := by
  rcases sign with rfl | rfl
  · rw [one_mul] at e
    have a := vacuum_key i _ _ (e.symm.trans (col_eq 0 (twistOne j)))
    exact ⟨rfl,(show ∀ x y, twistExponent x = 0 →
      scaledSKey x 0 = scaledSKey (twistOne y) 0 → x = twistOne y by decide +kernel) i j h a⟩
  · have q : col 0 i = ↑(-(scaledSKey (twistOne j) 0).1) +
        ↑(-(scaledSKey (twistOne j) 0).2) * (φ : ℂ) := by
      rw [col_eq] at e
      rw [Int.cast_neg,Int.cast_neg]
      linear_combination e
    have a := vacuum_key i _ _ q
    exact False.elim ((show ∀ x y, twistExponent x = 0 →
      scaledSKey x 0 ≠ (-(scaledSKey (twistOne y) 0).1,-(scaledSKey (twistOne y) 0).2)
      by decide +kernel) i j h a)

namespace Datum
variable (a : Datum)

theorem twist_one (i : Label) : a.t i = 1 ↔ twistExponent i = 0 := by
  have b : twistExponent i < 60 := (show ∀ j, twistExponent j < 60 by decide) i
  exact ⟨fun h => Nat.eq_zero_of_dvd_of_lt ((a.prim.pow_eq_one_iff_dvd _).mp h) b,
    fun h => by rw [t,h,pow_zero]⟩

theorem image (σ : ℂ ≃ₐ[ℚ] ℂ) (j k : Fin 7)
    (e : σ (col 0 (twistOne j)) = col 0 (twistOne k)) (i : Label) :
    σ (a.S i (twistOne j)) = a.S i (twistOne k) := by
  obtain ⟨π,ε,sg,move,tw⟩ := a.galois σ
  have z : a.t (π (twistOne j)) = 1 := by
    rw [t,← tw, (show ∀ x, twistExponent (twistOne x) = 0 by decide) j,pow_zero,map_one,map_one]
  have q : col 0 (twistOne k) = ε (twistOne j) * col 0 (π (twistOne j)) := by
    rw [← e,← a.vacuum,← a.vacuum,a.symm (twistOne j),map_mul,map_ofNat,
      move,a.symm 0,mul_left_comm]
  obtain ⟨s,v⟩ := vacuum_unique _ ((a.twist_one _).mp z) k (sg _) q
  rw [move,s,v,one_mul]

theorem fixed_B (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Label) : σ (a.S i 2) = a.S i 2 := by
  refine a.image σ 2 2 ?_ i
  rw [show col 0 (twistOne 2) = 15 by norm_num [col,scaledS,scaledSKey,twistOne]]
  exact map_ofNat σ 15

theorem reduce_pow (n : ℕ) : a.z^n = a.z^(n%60) := by
  have h := congrArg (fun i : ℕ => a.z ^ i) (Nat.mod_add_div n 60)
  simpa only [pow_add,pow_mul,a.prim.pow_eq_one,one_pow,mul_one] using h.symm

theorem conjugate_phi (σ : ℂ ≃ₐ[ℚ] ℂ) (h : σ a.z = a.z^7) :
    σ (φ : ℂ) = 1 - (φ : ℂ) := by
  have ne : a.z^12 ≠ 1 := by
    intro eq
    exact (by decide : ¬ 60 ∣ 12) ((a.prim.pow_eq_one_iff_dvd _).mp eq)
  have eq : 1 + a.z^12 + a.z^24 + a.z^36 + a.z^48 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination a.prim.pow_eq_one
  rw [a.emb,map_add,map_add,map_one,map_pow,map_pow,h,← pow_mul,← pow_mul,
    a.reduce_pow (7*12),a.reduce_pow (7*48)]
  norm_num
  linear_combination eq

theorem column1 : a.Column 1 := by
  obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism
    (by decide : 0 < 60) (by decide : Nat.Coprime 60 7)
  have q (i : Label) : σ (col 0 i) = col 1 i := by
    have pair := (show ∀ x, scaledSKey x 1 =
      ((scaledSKey x 0).1 + (scaledSKey x 0).2, -(scaledSKey x 0).2) by decide +kernel) i
    rw [col_eq,col_eq,map_add,map_mul,map_intCast,map_intCast,
      a.conjugate_phi σ (h _ a.prim.pow_eq_one),pair]
    push_cast
    ring
  have d : σ (col 0 (twistOne 0)) = col 0 (twistOne 1) := by
    rw [q]
    rfl
  intro i
  rw [← q,← a.vacuum,map_mul,map_ofNat]
  exact congrArg (60 * ·) (a.image σ 0 1 d i).symm

end Datum
end Modular
end CatLib.MoritaClassification
