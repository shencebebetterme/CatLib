/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:18:36 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicMean

/-! # Orthogonality across one prime layer of a cyclotomic ring -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open scoped ComplexConjugate Classical
open Finset
set_option maxHeartbeats 900000
variable {N m p : ℕ} {w x : ℂ}

def eval (w : ℂ) (a : Fin p → ℂ) := ∑ i, w ^ i.val * a i

private theorem orthogonal (hp : 0 < p) (hw : IsPrimitiveRoot w p) (i j : Fin p) :
    ∑ k : Fin p, (w ^ k.val) ^ i.val * conj ((w ^ k.val) ^ j.val) =
      if i = j then (p : ℂ) else 0 := by
  let z := w ^ i.val / w ^ j.val
  have unit : ‖w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hw.pow_eq_one hp.ne'
  have term (k : Fin p) :
      (w ^ k.val) ^ i.val * conj ((w ^ k.val) ^ j.val) = z ^ k.val := by
    rw [← Complex.inv_eq_conj (by simp [norm_pow, unit]), ← div_eq_mul_inv, pow_right_comm,
      pow_right_comm w _ j.val, ← div_pow]
  simp_rw [term]
  split
  · subst j
    have ne : w ≠ 0 := hw.ne_zero hp.ne'
    simp [z, ne]
  rename_i ne
  have nz : z ≠ 1 := fun h => ne (Fin.ext (hw.pow_inj i.isLt j.isLt
    ((div_eq_one_iff_eq (pow_ne_zero _ (hw.ne_zero hp.ne'))).mp h)))
  apply mul_right_cancel₀ (sub_ne_zero.mpr nz)
  rw [← Finset.sum_range (fun k => z ^ k), geom_sum_mul, zero_mul]
  simp [z, div_pow, pow_right_comm w i.val p, pow_right_comm w j.val p, hw.pow_eq_one]

private theorem parseval (hp : 0 < p) (hw : IsPrimitiveRoot w p) (a : Fin p → ℂ) :
    ∑ k : Fin p, ‖eval (w ^ k.val) a‖ ^ 2 = p * ∑ i, ‖a i‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, eval, map_sum, map_mul,
    sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have step (i : Fin p) :
      ∑ k : Fin p, conj ((w ^ k.val) ^ i.val) * conj (a i) * ((w ^ k.val) ^ j.val * a j) =
        (if j = i then (p : ℂ) else 0) * (conj (a i) * a j) := by
    rw [← orthogonal hp hw j i, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [step]
  simp

namespace Sample
variable (A : Sample N)

theorem parseval_mass (hp : 0 < p) (hw : IsPrimitiveRoot w p) (a : Fin p → ℂ) :
    ∑ k : Fin p, A.mass (eval (w ^ k.val) a) = p * ∑ i, A.mass (a i) := by
  simp only [mass, ← sum_div, ← mul_div_assoc]
  rw [sum_comm, sum_comm (s := univ (α := Fin p)) (t := univ (α := Fin A.size)), mul_sum]
  refine congrArg (· / (A.size : ℝ)) (sum_congr rfl fun i _ => ?_)
  simpa only [eval, map_sum, map_pow, map_mul] using
    parseval hp (hw.map_of_injective (A.g i).injective) (fun j => A.g i (a j))

theorem mass_unit (hw : w ^ p = 1) (hp : 0 < p) (x : ℂ) :
    A.mass (w * x) = A.mass x := by
  have unit (i) : ‖A.g i w‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by rw [← map_pow, hw, map_one] : A.g i w ^ p = 1) hp.ne'
  simp [mass, map_mul, unit]

theorem mass_diff (a : Fin p → ℂ) :
    (∑ i, ∑ j, A.mass (a i - a j)) =
      2 * (p * ∑ i, A.mass (a i) - A.mass (∑ i, a i)) := by
  have dist (v : Fin p → ℂ) : (∑ i, ∑ j, ‖v i - v j‖ ^ 2) =
      2 * (p * ∑ i, ‖v i‖ ^ 2 - ‖∑ i, v i‖ ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_ofNat, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      map_sum, map_sub, sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    ring
  simp only [mass, ← sum_div, ← mul_div_assoc, ← sub_div, map_sub, map_sum]
  rw [sum_comm (s := univ (α := Fin p)) (t := univ (α := Fin A.size))
    (f := fun i k => ‖A.g k (a i)‖ ^ 2), mul_sum, ← sum_sub_distrib, mul_sum]
  conv_lhs => arg 1; enter [2, i]; rw [sum_comm]
  rw [sum_comm]
  exact congrArg (· / (A.size : ℝ)) (sum_congr rfl fun k _ => dist (fun i => A.g k (a i)))

end Sample

/-- Split the roots according to their `m`-th powers. -/
theorem expand (hm : 0 < m) (hp : 0 < p) (hw : IsPrimitiveRoot (w ^ m) p)
    (hx : x ∈ R (m * p)) : ∃ a : Fin p → ℂ, (∀ i, a i ∈ R m) ∧ x = eval w a := by
  let U : Submonoid ℂ := { carrier := {z | z ^ (m * p) = 1}
                           one_mem' := one_pow _
                           mul_mem' := fun {a b} ha hb => (mul_pow a b _).trans
                             ((congrArg₂ (· * ·) ha hb).trans (one_mul _)) }
  change x ∈ (Algebra.adjoin ℤ (U : Set ℂ)).toSubmodule at hx
  rw [Algebra.adjoin_eq_span, U.closure_eq] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    let : NeZero p := ⟨hp.ne'⟩
    obtain ⟨i, hi, eq⟩ := hw.eq_pow_of_pow_eq_one (show (z ^ m) ^ p = 1 by rw [← pow_mul]; exact hz)
    let j : Fin p := ⟨i, hi⟩
    have ne : w ≠ 0 := fun h => hw.ne_zero hp.ne' (by rw [h, zero_pow hm.ne'])
    have mem : z / w ^ i ∈ R m := root_mem (by
      rw [div_pow, pow_right_comm, eq, div_self (by rw [← eq]; exact pow_ne_zero _ (hw.ne_zero hp.ne'))])
    refine ⟨fun k => if k = j then z / w ^ i else 0, fun k => ?_, ?_⟩
    · dsimp only; split <;> [exact mem; exact zero_mem _]
    simp [eval, j, mul_div_cancel₀ _ (pow_ne_zero i ne)]
  | zero => exact ⟨fun _ => 0, fun _ => zero_mem _, by simp [eval]⟩
  | add _ _ _ _ h k =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨b, hb, rfl⟩ := k
    exact ⟨fun i => a i + b i, fun i => add_mem (ha i) (hb i), by simp [eval, mul_add, sum_add_distrib]⟩
  | smul c _ _ h =>
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨fun i => c • a i, fun i => (R m).toSubmodule.smul_mem c (ha i),
      by simp only [eval, Finset.smul_sum, mul_smul_comm]⟩

private theorem lift_power (hm : 0 < m) (hp : p.Prime) (k : ℕ)
    (cop : p.Coprime k) (mod : k ≡ 1 [MOD m]) :
    ∃ σ : Aut, (∀ x ∈ R m, σ x = x) ∧ ∀ z : ℂ, z ^ (m * p) = 1 → σ z = z ^ k := by
  have c : k.Coprime m := Nat.coprime_of_mul_modEq_one 1 (by simpa using mod)
  obtain ⟨σ, h⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos hm hp.pos) (c.symm.mul_left cop)
  refine ⟨σ, fun x hx => ring_ext (σ := σ.toRingEquiv.toRingHom) (τ := RingHom.id ℂ) ?_ hx, h⟩
  intro z hz
  change σ z = z
  rw [h z (by rw [pow_mul, hz, one_pow]), pow_eq_pow_of_modEq mod hz, pow_one]

namespace Sample
variable (A : Sample N) (hm : 0 < m) (hp : p.Prime) (dv : m * p ∣ N)
    {a : Fin p → ℂ} (ha : ∀ i, a i ∈ R m)
include hm hp dv ha

omit hm hp in
private theorem eval_mem (hw : w ^ (m * p) = 1) : eval w a ∈ R N :=
  ring_mono dv (sum_mem fun i _ => mul_mem (pow_mem (root_mem hw) _)
    (ring_mono (dvd_mul_right _ _) (ha i)))

theorem repeated (hd : p ∣ m) (hw : IsPrimitiveRoot w (m * p)) :
    A.mass (eval w a) = ∑ i, A.mass (a i) := by
  have ht : IsPrimitiveRoot (w ^ m) p := hw.pow (Nat.mul_pos hm hp.pos) rfl
  let b := fun i : Fin p => w ^ i.val * a i
  have eq (k : Fin p) : A.mass (eval ((w ^ m) ^ k.val) b) = A.mass (eval w a) := by
    have c : m.Coprime (1 + m * k.val) := by simp
    obtain ⟨σ, fix, h⟩ := lift_power hm hp _ (c.coprime_dvd_left hd) (by simp [Nat.ModEq])
    rw [← A.mass_perm σ (eval_mem dv ha hw.pow_eq_one)]
    simp only [eval, b, map_sum, map_mul, map_pow, h w hw.pow_eq_one, pow_add, pow_one,
      pow_mul, mul_pow, fun i => fix _ (ha i)]
    congr 1
    exact sum_congr rfl fun _ _ => by ring
  have step := A.parseval_mass hp.pos ht b
  have term (i) : A.mass (b i) = A.mass (a i) :=
    A.mass_unit (by rw [pow_right_comm, hw.pow_eq_one, one_pow]) (Nat.mul_pos hm hp.pos) _
  simp only [eq, term, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at step
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) step

theorem fresh (hd : ¬p ∣ m) (hw : IsPrimitiveRoot w p) :
    (∑ i, ∑ j, A.mass (a i - a j)) = 2 * (p - 1 : ℝ) * A.mass (eval w a) := by
  have eq (k : Fin p) (hk : k.val ≠ 0) :
      A.mass (eval (w ^ k.val) a) = A.mass (eval w a) := by
    let t := Nat.chineseRemainder (hp.coprime_iff_not_dvd.mpr hd) k.val 1
    have cop : p.Coprime t.val := hp.coprime_iff_not_dvd.mpr fun h =>
      hk (Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp
        (t.property.1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))) k.isLt)
    obtain ⟨σ, fix, h⟩ := lift_power hm hp _ cop t.property.2
    have top : w ^ (m * p) = 1 := by rw [Nat.mul_comm, pow_mul, hw.pow_eq_one, one_pow]
    rw [← A.mass_perm σ (eval_mem dv ha top)]
    simp only [eval, map_sum, map_mul, map_pow, h w top, fun i => fix _ (ha i),
      pow_eq_pow_of_modEq t.property.1 hw.pow_eq_one]
  let z : Fin p := ⟨0, hp.pos⟩
  have step := A.parseval_mass hp.pos hw a
  rw [← add_sum_erase _ _ (mem_univ z), sum_congr (s₂ := univ.erase z) rfl
    (fun k hk => eq k (fun h => (mem_erase.mp hk).1 (Fin.ext h))),
    sum_const, card_erase_of_mem (mem_univ z), card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_sub hp.pos, Nat.cast_one, show eval (w ^ z.val) a = ∑ i, a i by simp [eval, z]] at step
  rw [A.mass_diff]
  linarith

end Sample
end CatLib.CyclotomicMean
