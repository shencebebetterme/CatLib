/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:04:08 +08:00
-/
module

public import CatLib.GroupTheory.CubicMultiplier.Exact

/-! # Local diagonal words and commuting projective lifts at coprime orders -/

@[expose] public section
noncomputable section
namespace CatLib.TranslationSpectrum
open CongruenceProjection Subgroup
open scoped MatrixGroups Classical commutatorElement
set_option backward.isDefEq.respectTransparency false

variable {R : Type*} [CommRing R]

def torus (R : Type*) [CommRing R] : Rˣ →* SL(2,R) where
  toFun := diagonal
  map_one' := by
    apply Subtype.ext
    change !![(↑(1:Rˣ):R),0;0,_] = 1
    ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := by
    apply Subtype.ext
    change !![_,0;0,_] = !![_,0;0,_] * !![_,0;0,_]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem torus_central {v : Rˣ} (hv : v^2 = 1) (X : SL(2,R)) : Commute (torus R v) X := by
  have e : v⁻¹ = v := inv_eq_of_mul_eq_one_right (by rw [← sq,hv])
  apply Subtype.ext
  change !![(v:R),0;0,(↑v⁻¹:R)] * X.val = X.val * !![(v:R),0;0,(↑v⁻¹:R)]
  rw [e]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,mul_comm]

theorem opposite (x : R) : inversion R * upper x * (inversion R)⁻¹ = lower (-x) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change !![0,-1;1,0]*!![1,x;0,1] = !![1,0;-x,1]*!![0,-1;1,0]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

theorem torus_word (u : Rˣ) (a b : R) (h : 1+a*b = (u:R)) :
    upper a * lower b * upper (-a*(↑u⁻¹:R)) * lower (-b*(u:R)) = torus R u := by
  have inv : (1+a*b)*(↑u⁻¹:R) = 1 := by rw [h,u.mul_inv]
  have first : upper a * lower b * upper (-a*(↑u⁻¹:R)) =
      (⟨!![(u:R),0;b,(↑u⁻¹:R)],by simp [Matrix.det_fin_two_of]⟩ : SL(2,R)) := by
    apply Subtype.ext
    change !![1,a;0,1]*!![1,0;b,1]*!![1,_;0,1] = !![_,0;b,_]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · exact h
    · linear_combination -a * inv
    · linear_combination -inv
  rw [first]
  apply Subtype.ext
  change !![_,0;b,_]*!![1,0;_,1] = !![_,0;0,_]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  linear_combination -b * u.inv_mul

theorem word {N : ℕ} [NeZero N] (v : (ZMod N)ˣ) (m : ℕ)
    (h : ∃ k : ZMod N, 1+(m:ZMod N)^2*k = (v:ZMod N)) :
    let A := upper (m:ZMod N)
    let B := inversion (ZMod N)*A*(inversion (ZMod N))⁻¹
    ∃ i j k l : ℕ, A^i * B^j * A^k * B^l = torus (ZMod N) v := by
  obtain ⟨k,hk⟩ := h
  have op (x : ZMod N) : (inversion (ZMod N)*upper (m:ZMod N)*(inversion (ZMod N))⁻¹)^x.val =
      lower (-(m*x)) := by
    rw [← MulAut.conj_apply,← map_pow,upper_pow,ZMod.natCast_zmod_val,MulAut.conj_apply,opposite]
  refine ⟨k.val,(-1 : ZMod N).val,(-k*(↑v⁻¹:ZMod N)).val,(v:ZMod N).val,?_⟩
  rw [op,op,upper_pow,upper_pow,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_neg_one,
    neg_neg,← mul_assoc,mul_neg,← neg_mul]
  simpa only [neg_mul] using torus_word v (m*k) m (by rw [← hk];ring)

theorem coprime_lift {G H : Type*} [Group G] [Group H] (f : G →* H)
    (cent : ∀ z, f z = 1 → z ∈ center G) {x y : G} (h : Commute (f x) (f y))
    {m n : ℕ} (cop : m.Coprime n) (hx : f x ^ m = 1) (hy : f y ^ n = 1) : Commute x y := by
  have c := cent ⁅x,y⁆ (by rw [map_commutatorElement,h.commutator_eq])
  have a : ⁅x,y⁆ ^ m = 1 := by
    rw [Commute.commutatorElement_pow_left (show Commute x ⁅x,y⁆ from mem_center_iff.mp c x),
      commutatorElement_eq_one_iff_mul_comm]
    exact (mem_center_iff.mp (cent _ ((map_pow f x m).trans hx)) y).symm
  have b : ⁅x,y⁆ ^ n = 1 := by
    rw [Commute.commutatorElement_pow_right (show Commute y ⁅x,y⁆ from mem_center_iff.mp c y),
      commutatorElement_eq_one_iff_mul_comm]
    exact mem_center_iff.mp (cent _ ((map_pow f y n).trans hy)) x
  exact commutatorElement_eq_one_iff_commute.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
    (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one b))))

end CatLib.TranslationSpectrum
