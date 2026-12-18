/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:30:06 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Refinement

/-! # Gauss sums and odd torsion for bicharacters -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (χ : A → A → ℂˣ) (ψ : B → B → ℂˣ)

variable [Fintype A]

def killed (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {a | n • a = 0}
  add_mem' := fun {a b} ha hb => by
    change n • (a+b) = 0
    rw [smul_add,show n • a = 0 from ha,show n • b = 0 from hb,zero_add]
  neg_mem' := fun {a} ha => by
    change n • (-a) = 0
    rw [smul_neg,show n • a = 0 from ha,neg_zero]
  zero_mem' := smul_zero n

def torsion (A : Type*) [AddCommGroup A] [Fintype A] (n : ℕ) := Fintype.card (killed A n)

theorem torsion_pos (n : ℕ) : 0 < torsion A n := Fintype.card_pos

theorem torsion_sum (n : ℕ) :
    ∑ a : A, (if n • a = 0 then (1 : ℂ) else 0) = torsion A n := by
  change (∑ a : A, if a ∈ killed A n then (1 : ℂ) else 0) = _
  rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ killed A n)]
  simp [torsion]

@[simp] theorem torsion_one : torsion A 1 = 1 := by
  have t := torsion_sum (A := A) 1
  simpa using t.symm

def gauss (q : A → ℂˣ) (n : ℕ) : ℂ := ∑ a, (q a : ℂ)^n

def moment (n : ℕ) := gauss (fun a => χ a a) n

variable [IsNondegenerateBicharacter χ]

theorem norm_sum {q : A → ℂˣ} (norm : ∀ a, ‖(q a : ℂ)‖ = 1)
    (n : ℕ) (d : A → A)
    (mul : ∀ a b, q (a+b) ^ n = χ (d a) b * (q a ^ n * q b ^ n))
    (rad : ∀ a, d a = 0 → q a ^ n = 1) :
    (‖gauss q n‖ : ℂ) ^ 2 =
      Fintype.card A * (∑ a, if d a = 0 then (1 : ℂ) else 0) := by
  have e (a b : A) : (q (a+b) : ℂ)^n * conj ((q b : ℂ)^n) =
      (χ (d a) b : ℂ) * (q a : ℂ)^n := by
    rw [← Units.val_pow_eq_pow_val, mul,Units.val_mul,Units.val_mul,
      Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,mul_assoc,mul_assoc,
      Complex.mul_conj',norm_pow,norm,one_pow,Complex.ofReal_one,one_pow,mul_one]
  rw [← Complex.mul_conj',gauss,map_sum,Finset.mul_sum]
  have r (b : A) : (∑ a, (q a : ℂ)^n) * conj ((q b : ℂ)^n) =
      ∑ a, (χ (d a) b : ℂ) * (q a : ℂ)^n := by
    rw [← Equiv.sum_comp (Equiv.addRight b) (fun a => (q a : ℂ)^n),Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => e a b
  simp_rw [r]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul,sum_bicharacter_eq_ite (χ := χ)]
  split
  · rename_i h
    rw [← Units.val_pow_eq_pow_val,rad _ h,Units.val_one]
  · rw [mul_zero,zero_mul]

variable {χ} {q : A → ℂˣ}

theorem Refines.norm_gauss (e : Refines χ q) {n : ℕ} (hn : Odd n) :
    (‖gauss q n‖ : ℂ) ^ 2 = (Fintype.card A : ℂ) * torsion A n := by
  rw [← torsion_sum]
  exact norm_sum χ e.norm n (n • ·)
    (fun a b => by rw [e a b,mul_pow,mul_pow,nsmul_left χ]) (fun _ u => e.pow_odd hn u)

variable (χ)

theorem norm_moment (ho : Odd (Fintype.card A)) (n : ℕ) :
    (‖moment χ n‖ : ℂ) ^ 2 = (Fintype.card A : ℂ) * torsion A n := by
  let d := (fun a : A => (2*n) • a)
  have test (a : A) : d a = 0 ↔ n • a = 0 := by
    unfold d
    rw [mul_smul]
    refine ⟨fun e => ?_,fun e => by rw [e,smul_zero]⟩
    obtain ⟨j,hj⟩ := ho
    have z : Fintype.card A • (n • a) = 0 := card_nsmul_eq_zero
    rw [hj,add_smul,one_smul,mul_comm 2,mul_smul,e,smul_zero,zero_add] at z
    exact z
  have u (a : A) : ‖(χ a a : ℂ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card A)
      (by rw [← Units.val_pow_eq_pow_val,pow_card,Units.val_one]) Fintype.card_ne_zero
  rw [moment,norm_sum χ u n d]
  · simp_rw [test,torsion_sum]
  · intro a b
    unfold d
    rw [IsSymmetricBicharacter.map_add_left (χ := χ),
      IsSymmetricBicharacter.map_add_right (χ := χ),
      IsSymmetricBicharacter.map_add_right (χ := χ), IsSymmetricBicharacter.symm (χ := χ) b a,
      nsmul_left χ,pow_mul,sq,mul_pow,mul_pow,mul_pow,mul_pow]
    simp only [mul_assoc,mul_left_comm]
  · intro a e
    rw [← nsmul_left χ,(test a).mp e,IsSymmetricBicharacter.map_zero_left (χ := χ)]

theorem moment_ne_zero (ho : Odd (Fintype.card A)) (n : ℕ) : moment χ n ≠ 0 := by
  intro z
  have p := norm_moment χ ho n
  rw [z,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0)] at p
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (Nat.cast_ne_zero.mpr (torsion_pos n).ne')) p.symm

end CatLib.Bicharacter
