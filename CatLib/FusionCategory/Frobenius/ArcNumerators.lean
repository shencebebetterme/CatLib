/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:05:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdditiveArcs
public import CatLib.FusionCategory.Frobenius.SeparableEquation

/-! # Taylor numerators of separable elements -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {J k L S E : Type} [Field k] [Field L] [CommRing S] [CommRing E] {p n : ℕ}
local notation "R₀" => MvPolynomial J k
variable {w : J → ℕ} {i : MvPolynomial J k →+* S} {s : S} {b D : MvPolynomial J k}
    {P : Polynomial (MvPolynomial J k)}

def numerator (p n : ℕ) (w : J → ℕ) (i : R₀ →+* S) (s : S) (P : R₀[X]) : S[X] :=
  P.eval₂ (arc p w i) (C (s^(p^n)))

theorem numerator_map (y : S →+* E) :
    (numerator p n w i s P).map y = numerator p n w (y.comp i) (y s) P := by
  unfold numerator
  rw [← coe_mapRingHom,hom_eval₂,arc_map,coe_mapRingHom,map_C,map_pow]

variable [Fact p.Prime] [CharP L p]
    [Algebra (MvPolynomial J k) L] {τ : L →+* Truncated L (p^n)}

theorem numerator_image (hp : 0 < p) (ι : S →+* L)
    (e : ι.comp i = algebraMap R₀ L)
    (t : ∀ a, τ (algebraMap R₀ L a) = cut (p^n) (arc p w (algebraMap R₀ L) a))
    (r : ∀ x, reduce (pow_pos hp n) (τ x) = x)
    (h : aeval ((ι s)^(p^n)) P = algebraMap R₀ L b ^ (p^n) * ι s) :
    cut (p^n) ((numerator p n w i s P).map ι) =
      ct (p^n) (algebraMap R₀ L b ^ (p^n)) * τ (ι s) := by
  have eq (x : L) : τ (x^(p^n)) = ct (p^n) (x^(p^n)) := by
    rw [map_pow τ,cut_power (τ x) (pow_pos hp n),r]
  rw [numerator_map,e,numerator,hom_eval₂,
    show (cut (p^n)).comp (arc p w (algebraMap R₀ L)) =
      τ.comp (algebraMap R₀ L) from (RingHom.ext t).symm]
  change eval₂ _ (ct (p^n) _) P = _
  rw [← eq,← hom_eval₂,← aeval_def,h,map_mul τ,eq]

def Clears (i : R₀ →+* S) (D b : R₀) (x : S) : Prop :=
  ∃ (m : ℕ) (a : S), i b * a = i D ^ m * x

omit [Fact p.Prime] in
theorem clear_truncation {q : ℕ} {f : S[X]}
    (h : ∀ j < q, Clears i D b (f.coeff j)) :
    ∃ (m : ℕ) (a : S[X]), cut q (C (i b) * a) = cut q (C (i D ^ m) * f) := by
  choose d v hv using fun j : Fin q => h j.val j.isLt
  let m := Finset.univ.sup d
  let c (j : Fin q) := i D ^ (m - d j) * v j
  let a := ∑ j : Fin q, C (c j) * X^(j : ℕ)
  refine ⟨m,a,cut_eq.mpr fun r hr => ?_⟩
  let j : Fin q := ⟨r,hr⟩
  have e : a.coeff r = c j := by
    unfold a
    rw [finsetSum_coeff,Finset.sum_eq_single j]
    · simp [coeff_C_mul,coeff_X_pow,j]
    · intro l _ ne
      rw [coeff_C_mul,coeff_X_pow,ite_eq_right (fun eq => ne (Fin.ext eq.symm)),mul_zero]
    simp
  have le : d j ≤ m := Finset.le_sup (f := d) (Finset.mem_univ _)
  rw [coeff_C_mul,coeff_C_mul,e,show c j = i D ^ (m - d j) * v j from rfl,mul_left_comm,hv,← mul_assoc,
    ← pow_add,Nat.sub_add_cancel le]

end CatLib.Frobenius.External.Companion.Affine.Jets
