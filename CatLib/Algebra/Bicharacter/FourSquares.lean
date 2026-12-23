/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 07:14:57 +08:00
-/
module

public import CatLib.Algebra.Bicharacter.Homogeneous
public import Mathlib.NumberTheory.SumFourSquares
public import Mathlib.Tactic.Module

/-! # A four-square change of variables for quadratic Gauss sums -/

@[expose] public section
noncomputable section
namespace CatLib.Bicharacter
open scoped Classical ComplexConjugate
open IsSymmetricBicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {A : Type*} [AddCommGroup A] {χ : A → A → ℂˣ} {q : A → ℂˣ}

variable [IsSymmetricBicharacter χ]

theorem zsmul_left (n : ℤ) (x y : A) : χ (n • x) y = χ x y ^ n := by
  cases n with
  | ofNat n => simpa using nsmul_left χ n x y
  | negSucc n =>
    rw [Int.negSucc_eq,neg_smul,map_neg_left (χ:=χ),zpow_neg]
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_add,natCast_zsmul,zpow_natCast,nsmul_left χ]

theorem zsmul_right (n : ℤ) (x y : A) : χ x (n • y) = χ x y ^ n := by
  rw [IsSymmetricBicharacter.symm (χ:=χ),zsmul_left (χ:=χ),IsSymmetricBicharacter.symm (χ:=χ)]

namespace Four
local notation "V" => A × A

def pair (q : A → ℂˣ) (x : V) := q x.1 * q x.2
def dot (χ : A → A → ℂˣ) (x y : V) := χ x.1 y.1 * χ x.2 y.2
def rot (a b : ℤ) (x : V) : V := (a • x.1 - b • x.2,b • x.1 + a • x.2)
def quat (a b c d : ℤ) (x : (V) × (V)) : (V) × (V) :=
  (rot a b x.1 - rot c (-d) x.2,rot c d x.1 + rot a (-b) x.2)

omit [IsSymmetricBicharacter χ] in
theorem pair_add (e : Refines χ q) (x y : V) :
    pair q (x+y) = dot χ x y * (pair q x * pair q y) := by
  simp only [pair,dot,Prod.fst_add,Prod.snd_add,e _ _]
  ac_rfl

theorem pair_sub (e : Refines χ q) (h : Homogeneous q) (x y : V) :
    pair q (x-y) = (dot χ x y)⁻¹ * (pair q x * pair q y) := by
  have neg (a : A) : q (-a) = q a := by simpa using h (-1) a
  rw [sub_eq_add_neg,pair_add e]
  simp only [pair,dot,Prod.fst_neg,Prod.snd_neg,map_neg_right (χ:=χ),neg,mul_inv_rev]
  ac_rfl

theorem pair_rot (e : Refines χ q) (h : Homogeneous q) (a b : ℤ) (x : V) :
    pair q (rot a b x) = pair q x ^ (a^2 + b^2) := by
  simp only [pair,rot,sub_eq_add_neg,← neg_smul,e _ _,h _ _,zsmul_left,zsmul_right,
    zpow_neg,inv_zpow,← zpow_mul,neg_sq,mul_zpow,zpow_add]
  rw [mul_comm a b]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel

theorem adjoint (a b : ℤ) (x y : V) :
    dot χ (rot a b x) y = dot χ x (rot a (-b) y) := by
  simp only [dot,rot,sub_eq_add_neg,← neg_smul,map_add_left (χ:=χ),map_add_right (χ:=χ),
    zsmul_left,zsmul_right,neg_neg]
  ac_rfl

theorem rot_comm (a b c d : ℤ) (x : V) : rot a b (rot c d x) = rot c d (rot a b x) := by
  apply Prod.ext <;> dsimp [rot] <;> module

theorem norm (a b c d : ℤ) (x : (V) × (V)) :
    quat a (-b) (-c) (-d) (quat a b c d x) = (a^2+b^2+c^2+d^2) • x := by
  ext <;> simp only [quat,rot,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd] <;> module

def four (q : A → ℂˣ) (x : (V) × (V)) : ℂˣ := pair q x.1 * pair q x.2

theorem scale (e : Refines χ q) (h : Homogeneous q) (a b c d : ℤ) (x : (V) × (V)) :
    four q (quat a b c d x) = four q x ^ (a^2+b^2+c^2+d^2) := by
  simp only [four,quat,pair_add e,pair_sub e h,pair_rot e h,neg_sq]
  rw [adjoint,adjoint,rot_comm a (-b),show a^2+b^2+c^2+d^2=a^2+b^2+(c^2+d^2) by ring,
    zpow_add _ (a^2+b^2) (c^2+d^2),mul_zpow,mul_zpow]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_inv]
  abel

variable [Fintype A]

omit [AddCommGroup A] in
theorem fourth_sum (n : ℕ) :
    gauss q n ^ 4 = ∑ x : (V) × (V), (four q x : ℂ)^n := by
  simp only [gauss,four,pair,Fintype.sum_prod_type,Units.val_mul,mul_pow,
    ← Finset.mul_sum,← Finset.sum_mul]
  ring

theorem reversing (e : Refines χ q) (h : Homogeneous q) :
    ∃ f : ((V) × (V)) ≃ ((V) × (V)), ∀ x, four q (f x) = (four q x)⁻¹ := by
  let size := Fintype.card A
  obtain ⟨a,b,c,d,t⟩ := Nat.sum_four_squares (2*size-1)
  have pos : 0 < size := Fintype.card_pos
  have eq : (a:ℤ)^2+(b:ℤ)^2+(c:ℤ)^2+(d:ℤ)^2 = 2*(size:ℤ)-1 := by
    rw [← Nat.cast_one (R:=ℤ),← Nat.cast_ofNat (n:=2) (R:=ℤ),← Nat.cast_mul,
      ← Nat.cast_sub (by omega : 1 ≤ 2*size),← t]
    push_cast
    rfl
  have neg (x : A) : (2*(size:ℤ)-1) • x = -x := by
    rw [sub_smul,mul_smul,natCast_zsmul,show size • x = 0 from card_nsmul_eq_zero,
      smul_zero,one_smul,zero_sub]
  have inj : Function.Injective (quat (A:=A) a b c d) := by
    intro x y xy
    have w := congrArg (quat (a:ℤ) (-(b:ℤ)) (-(c:ℤ)) (-(d:ℤ))) xy
    rw [norm,norm,eq] at w
    have z (x : (V) × (V)) : (2*(size:ℤ)-1) • x = -x := by
      ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_neg,Prod.snd_neg,neg]
    rw [z,z] at w
    exact neg_injective w
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj),fun x => ?_⟩
  change four q (quat _ _ _ _ x) = _
  rw [scale e h,eq,zpow_sub,zpow_one]
  have r (y : A) : q y ^ (2*(size:ℤ)) = 1 := by
    rw [← Nat.cast_ofNat (n:=2) (R:=ℤ),← Nat.cast_mul,zpow_natCast]
    exact e.pow_twice card_nsmul_eq_zero
  simp only [four,pair,mul_zpow,r,one_mul]

theorem real_fourth (e : Refines χ q) (h : Homogeneous q) (n : ℕ) :
    conj (gauss q n ^ 4) = gauss q n ^ 4 := by
  obtain ⟨f,hf⟩ := reversing e h
  rw [fourth_sum,map_sum]
  conv_rhs => rw [← f.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  have unit : ‖(four q x : ℂ)‖ = 1 := by simp [four,pair,e.norm]
  rw [hf,map_pow,Units.val_inv_eq_inv_val,Complex.inv_eq_conj unit]

end Four
end CatLib.Bicharacter
