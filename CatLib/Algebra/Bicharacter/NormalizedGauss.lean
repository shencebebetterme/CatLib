/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:16:33 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.FourSquares

/-! # The normalized Gauss sum of a possibly degenerate quadratic form -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
open IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A : Type*} [AddCommGroup A] {χ : A → A → ℂˣ} {q : A → ℂˣ}

variable [Fintype A] [IsSymmetricBicharacter χ]

def radical (χ : A → A → ℂˣ) (n : ℕ) : Finset A :=
  Finset.univ.filter fun a => ∀ b, χ a b ^ n = 1

def scale (χ : A → A → ℂˣ) (n : ℕ) : ℝ :=
  Real.sqrt (Fintype.card A * ((radical χ n).card : ℝ))

def gamma (χ : A → A → ℂˣ) (q : A → ℂˣ) (n : ℕ) : ℂ :=
  gauss q n / scale χ n

theorem scale_pos (χ : A → A → ℂˣ) [IsSymmetricBicharacter χ] (n : ℕ) :
    0 < scale χ n := by
  have h : 0 < (radical χ n).card := Finset.card_pos.mpr ⟨0, by
    simp [radical,map_zero_left (χ:=χ)]⟩
  unfold scale
  positivity

theorem Refines.norm_radical (e : Refines χ q) (n : ℕ)
    (triv : ∀ a ∈ radical χ n, q a ^ n = 1) :
    ‖gauss q n‖ = scale χ n := by
  have aux (a : A) : (∑ b, (χ a b : ℂ)^n) =
      if a ∈ radical χ n then (Fintype.card A : ℂ) else 0 := by
    simp_rw [← Units.val_pow_eq_pow_val]
    split
    · rename_i h
      simp [(Finset.mem_filter.mp h).2]
    · rename_i h
      by_contra nz
      apply h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,constant_of_nonzero_sum
        (fun b => χ a b ^ n) (fun b c => by rw [map_add_right (χ:=χ),mul_pow]) nz⟩
  have row (b : A) : (∑ a, (q a : ℂ)^n) * conj ((q b : ℂ)^n) =
      ∑ a, (χ a b : ℂ)^n * (q a : ℂ)^n := by
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun a => (q a : ℂ)^n),Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (q (a+b) : ℂ)^n * _ = _
    rw [e a b,Units.val_mul,Units.val_mul,mul_pow,mul_pow,mul_assoc,mul_assoc,
      Complex.mul_conj',norm_pow,e.norm,one_pow,Complex.ofReal_one,one_pow,mul_one]
  have t : (‖gauss q n‖ : ℂ)^2 = Fintype.card A * ((radical χ n).card : ℂ) := by
    rw [← Complex.mul_conj',gauss,map_sum,Finset.mul_sum]
    simp_rw [row]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,aux,ite_mul,zero_mul]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    refine Eq.trans (Finset.sum_congr rfl (g:=fun _ => (Fintype.card A : ℂ)) ?_) ?_
    · intro a ha
      rw [← Units.val_pow_eq_pow_val,triv a ha,Units.val_one,mul_one]
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  symm
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr
  exact_mod_cast t.symm

omit [IsSymmetricBicharacter χ] in
theorem Refines.gamma_vanish (e : Refines χ q) (n : ℕ) (a : A)
    (ha : a ∈ radical χ n) (ne : q a ^ n ≠ 1) : gamma χ q n = 0 := by
  have w := Equiv.sum_comp (Equiv.addLeft a) fun b => (q b : ℂ)^n
  have t (b : A) : (q (a+b) : ℂ)^n = (q a : ℂ)^n * (q b : ℂ)^n := by
    rw [← Units.val_pow_eq_pow_val,e a b,mul_pow,(Finset.mem_filter.mp ha).2 b,
      one_mul,mul_pow,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  simp only [Equiv.coe_addLeft,t,← Finset.mul_sum] at w
  suffices z : gauss q n = 0 by rw [gamma,z,zero_div]
  by_contra nz
  exact ne (Units.ext (by rw [Units.val_pow_eq_pow_val]
                          exact mul_right_cancel₀ nz (w.trans (one_mul _).symm)))

theorem Refines.gamma_unit (e : Refines χ q) (n : ℕ)
    (triv : ∀ a ∈ radical χ n, q a ^ n = 1) : ‖gamma χ q n‖ = 1 := by
  rw [gamma,norm_div,e.norm_radical n triv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (scale_pos _ _),div_self (scale_pos _ _).ne']

theorem Refines.gamma_eight (e : Refines χ q) (h : Homogeneous q) (n : ℕ)
    (triv : ∀ a ∈ radical χ n, q a ^ n = 1) : gamma χ q n ^ 8 = 1 := by
  have f : conj (gamma χ q n ^ 4) = gamma χ q n ^ 4 := by
    rw [gamma,div_pow,map_div₀,Four.real_fourth e h,map_pow,Complex.conj_ofReal]
  rw [show 8 = 4*2 by decide,pow_mul,sq]
  conv_lhs => rhs; rw [← f]
  rw [Complex.mul_conj',norm_pow,e.gamma_unit n triv,one_pow,Complex.ofReal_one,one_pow]

theorem Refines.gamma_cases (e : Refines χ q) (h : Homogeneous q) (n : ℕ) :
    gamma χ q n = 0 ∨ gamma χ q n ^ 8 = 1 := by
  by_cases t : ∀ a ∈ radical χ n, q a ^ n = 1
  · exact .inr (e.gamma_eight h n t)
  push Not at t
  obtain ⟨a,ha,ne⟩ := t
  exact .inl (e.gamma_vanish n a ha ne)

section Perfect
variable (χ) [IsNondegenerateBicharacter χ]
omit [IsSymmetricBicharacter χ]

theorem mem_radical (n : ℕ) (a : A) :
    a ∈ radical χ n ↔ n • a = 0 := by
  simp only [radical,Finset.mem_filter,Finset.mem_univ,true_and,← nsmul_left χ]
  exact ⟨IsNondegenerateBicharacter.eq_zero_of_forall_eq_one (χ:=χ) _,fun h b => by
    rw [h,map_zero_left (χ:=χ)]⟩

theorem scale_eq (n : ℕ) :
    scale χ n = Real.sqrt (Fintype.card A : ℝ) * Real.sqrt (torsion A n : ℝ) := by
  have eq : (radical χ n).card = torsion A n := by
    apply Nat.cast_injective (R:=ℂ)
    rw [← torsion_sum,Finset.sum_boole]
    have e : radical χ n = Finset.univ.filter (fun a : A => n • a = 0) := by
      ext a
      rw [mem_radical,Finset.mem_filter]
      simp
    rw [e]
  rw [scale,eq,Real.sqrt_mul (by positivity)]

theorem gamma_one (q : Refinements χ) : ‖gamma χ q.val 1‖ = 1 :=
  q.property.gamma_unit 1 fun a ha => by
    rw [mem_radical,one_smul] at ha
    rw [ha,q.property.zero,one_pow]

theorem gamma_trivial (q : Refinements χ) {n : ℕ} (dv : 2*Fintype.card A ∣ n) :
    gamma χ q.val n = 1 := by
  have p (a : A) : q.val a ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one
      (q.property.pow_twice card_nsmul_eq_zero)).trans dv)
  have all : radical χ n = Finset.univ := by
    ext a
    rw [mem_radical]
    obtain ⟨j,rfl⟩ := dv
    rw [mul_comm,mul_smul,mul_smul,card_nsmul_eq_zero,smul_zero,smul_zero]
    simp
  have sq : scale χ n = Fintype.card A := by
    rw [scale,all,Finset.card_univ,Real.sqrt_mul_self (by positivity)]
  rw [gamma,sq,gauss]
  simp only [← Units.val_pow_eq_pow_val,p,Units.val_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Complex.ofReal_natCast]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

end Perfect

end CatLib.Bicharacter
