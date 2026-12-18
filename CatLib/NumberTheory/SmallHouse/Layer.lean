/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:47:31 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.ThreeTerms
public import CatLib.NumberTheory.SmallHouse.Sparsity

/-! # Descent along prime layers of a small cyclotomic integer -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {m p : ℕ} {w v r x : ℂ} {a : Fin p → ℂ}

/-- The three numerical hypotheses needed for conductor descent. -/
structure Small (x : ℂ) : Prop where
  real : conj x = x
  big : 2 < ‖x‖
  bound : ∀ σ : Aut, ‖σ x‖ ≤ 76/33

theorem layer_map (hm : 0 < m) (hp : 0 < p) (hw : w^(m*p) = 1)
    (ha : ∀ i, a i ∈ R m) {k : ℕ} (cop : p.Coprime k) (mod : k ≡ 1 [MOD m]) :
    ∃ σ : Aut, σ (eval w a) = eval (w^k) a := by
  have c : k.Coprime m := Nat.coprime_of_mul_modEq_one 1 (by simpa using mod)
  obtain ⟨σ,h⟩ := CyclotomicProjection.power_automorphism (Nat.mul_pos hm hp) (c.symm.mul_left cop)
  have fix (i) : σ (a i) = a i := by
    apply ring_ext (σ := σ.toRingEquiv.toRingHom) (τ := RingHom.id ℂ) _ (ha i)
    intro z hz
    change σ z = z
    rw [h z (by rw [pow_mul,hz,one_pow]),pow_eq_pow_of_modEq mod hz,pow_one]
  exact ⟨σ,by simp only [eval,map_sum,map_pow,map_mul,h w hw,fix]⟩

theorem Small.frequency (small : Small x) (hm : 0 < m) (order : Nat.Coprime 2 p ∨ p = 8) (hp : 5 ≤ p)
    (hr : IsPrimitiveRoot r p) (hv : v^(m*p) = 1) (ha : ∀ i, a i ∈ R m)
    (card : (supportOf a).card ≤ 3) (start : ℕ) (e : x = eval (r^start*v) a)
    (cover : ∀ k < p, (10 ≤ p → k ≠ 0) → ∃ σ : Aut, σ x = eval (r^k*v) a) :
    ∀ i, a i ≠ 0 → ¬ Nat.Coprime i.val p := by
  have pos := Nat.mul_pos hm (by omega : 0 < p)
  have rm : r ∈ R (m*p) := ring_mono (dvd_mul_left _ _) (root_mem hr.pow_eq_one)
  have am (i) := ring_mono (dvd_mul_right m p) (ha i)
  have vm : v ∈ R (m*p) := root_mem hv
  have xm : x ∈ R (m*p) := by
    rw [e,eval]
    exact sum_mem fun i _ => mul_mem (pow_mem (mul_mem (pow_mem rm start) vm) _) (am i)
  let u (i : Fin p) := r^i.val
  let b (i : Fin p) := v^i.val*a i
  have root (i) : u i ^p = 1 := by rw [show u i = r^i.val from rfl,pow_right_comm,hr.pow_eq_one,one_pow]
  have inj : Function.Injective u := fun i j h => Fin.ext (hr.pow_inj i.isLt j.isLt h)
  have id (k) : wave (supportOf a) u b k = eval (r^k*v) a := by
    rw [wave,eval]
    refine (sum_congr rfl ?_).trans (sum_subset (filter_subset _ _) ?_)
    · intro i _
      simp only [u,b,mul_pow,pow_right_comm r i.val k,mul_assoc]
    · intro i _ hi
      have z : a i = 0 := by simpa [supportOf] using hi
      rw [z,mul_zero]
  have nz : v ≠ 0 := by intro h; rw [h,zero_pow pos.ne'] at hv; exact zero_ne_one hv
  have only := no_primitive (s := supportOf a) pos order hp root inj (fun i => pow_mem rm _)
    (fun i => show b i ∈ R (m*p) from mul_mem (pow_mem vm _) (am i))
    (fun i hi => mul_ne_zero (pow_ne_zero _ nz) (mem_filter.mp hi).2) card
    (fun k hk ok => by
      obtain ⟨σ,h⟩ := cover k hk ok
      rw [id,← h,conj_comm pos xm,small.real])
    (fun τ k hk ok => by
      obtain ⟨σ,h⟩ := cover k hk ok
      rw [id,← h]
      exact small.bound (σ.trans τ))
    start (by rw [id,← e]; exact small.big)
  exact fun i hi cop => only i (mem_filter.mpr ⟨mem_univ _,hi⟩) (hr.pow_of_coprime _ cop)

theorem Small.descend (small : Small x) (hm : 0 < m) (prime : p.Prime) (hp : 5 ≤ p)
    (hr : IsPrimitiveRoot r p) (hv : v^(m*p) = 1) (ha : ∀ i, a i ∈ R m)
    (card : (supportOf a).card ≤ 3) (start : ℕ) (e : x = eval (r^start*v) a)
    (cover : ∀ k < p, (10 ≤ p → k ≠ 0) → ∃ σ : Aut, σ x = eval (r^k*v) a) :
    x ∈ R m := by
  have cop := (prime.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm
  have only := small.frequency hm (.inl cop) hp hr hv ha card start e cover
  rw [e,eval]
  apply sum_mem
  intro i _
  by_cases hi : a i = 0
  · rw [hi,mul_zero]; exact zero_mem _
  have z : i.val = 0 := by
    by_contra ne
    exact only i hi (prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero ne) i.isLt)).symm
  rw [z,pow_zero,one_mul]
  exact ha i


theorem Small.mass (small : Small x) (h5 : x^2 ≠ 5) (A : Sample m) (hx : x ∈ R m) :
    A.mass x < 23/6 := by
  apply A.small_mass hx small.bound
  · intro e
    have q := congrArg norm e
    rw [norm_mul,RCLike.norm_conj] at q
    norm_num at q
    nlinarith [small.big]
  · rwa [small.real,← sq]

theorem Small.repeated (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m)
    (prime : p.Prime) (hp : 5 ≤ p) (hd : p ∣ m) (hx : x ∈ R (m*p)) : x ∈ R m := by
  have pos := Nat.mul_pos hm prime.pos
  obtain ⟨w,hw⟩ := Sample.primitive pos.ne'
  have hr : IsPrimitiveRoot (w^m) p := hw.pow pos rfl
  obtain ⟨a,ha,e⟩ := expand hm prime.pos hr hx
  obtain ⟨A⟩ := sample pos
  have less := small.mass h5 A hx
  rw [e,A.repeated hm prime dvd_rfl ha hd hw] at less
  have lt := (A.count (fun i => ring_mono (dvd_mul_right m p) (ha i))).trans_lt less
  have card : (supportOf a).card < 4 := by exact_mod_cast (by linarith : ((supportOf a).card:ℝ) < 4)
  apply small.descend hm prime hp hr hw.pow_eq_one ha (by omega) 0 (by simpa using e)
  intro k _ _
  have cop : m.Coprime (1+m*k) := by simp
  obtain ⟨σ,h⟩ := layer_map hm prime.pos hw.pow_eq_one ha (cop.coprime_dvd_left hd) (by simp [Nat.ModEq])
  exact ⟨σ,by rw [e,h,pow_add,pow_one,pow_mul,mul_comm w]⟩

theorem Small.fresh (small : Small x) (hm : 0 < m) (prime : p.Prime)
    (hp : 10 ≤ p) (hd : ¬ p ∣ m) (hw : IsPrimitiveRoot w p)
    (ha : ∀ i, a i ∈ R m) (e : x = eval w a) (card : (supportOf a).card ≤ 3) : x ∈ R m := by
  apply small.descend hm prime (by omega) hw (one_pow _) ha card 1 (by simpa using e)
  intro k hk ok
  let t := Nat.chineseRemainder (prime.coprime_iff_not_dvd.mpr hd) k 1
  have cop : p.Coprime t.val := prime.coprime_iff_not_dvd.mpr fun h =>
    ok hp (Nat.eq_zero_of_dvd_of_lt (Nat.modEq_zero_iff_dvd.mp
      (t.property.1.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))) hk)
  have top : w^(m*p) = 1 := by rw [Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  obtain ⟨σ,h⟩ := layer_map hm prime.pos top ha cop t.property.2
  exact ⟨σ,by rw [e,h,mul_one,pow_eq_pow_of_modEq t.property.1 hw.pow_eq_one]⟩

theorem Small.large_prime (small : Small x) (h5 : x^2 ≠ 5) (hm : 0 < m)
    (prime : p.Prime) (hp : 73 ≤ p) (hx : x ∈ R (m*p)) : x ∈ R m := by
  by_cases hd : p ∣ m
  · exact small.repeated h5 hm prime (by omega) hd hx
  obtain ⟨A⟩ := sample (Nat.mul_pos hm prime.pos)
  obtain ⟨w,a,hw,ha,e,le,lt⟩ := A.few hm prime hd hx (small.mass h5 A hx)
  apply small.fresh hm prime (by omega) hd hw ha e
  have pp : (73:ℝ) ≤ p := by exact_mod_cast hp
  by_contra! h
  have l : (4:ℝ) ≤ (supportOf a).card := by exact_mod_cast h
  have r : ((supportOf a).card:ℝ) ≤ 7 := by exact_mod_cast le
  nlinarith [mul_nonneg (sub_nonneg.mpr l)
    (by linarith : (0:ℝ) ≤ p - 4 - (supportOf a).card)]

end CatLib.CyclotomicMean
