/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:32:56 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Sines

/-! # Galois substitution in the type B vacuum entry -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType RootPairing QuantumGroup.Lusztig WeightModule
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "K" => 2*n+1
local notation "V" => Weight.vacuum (B n hn) (2*n+1)
variable (σ : ℂ ≃+* ℂ)

def onRoots (n k : ℕ) : Prop := ∀ z : ℂ, z^(16*n) = 1 → σ z = z^k

def sine (n m : ℕ) : ℝ := Real.sin (Real.pi * m / (8*n))

include hn in
theorem substitute {k : ℕ} (e : k % 4 = 1) (h : onRoots σ n k) (m : ℕ) :
    σ (sine n m) = (sine n (k*m) : ℂ) := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hi : σ Complex.I = Complex.I := by
    have iw : Complex.I^4 = 1 := by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq];norm_num
    have pow : Complex.I^(16*n) = 1 := by
      rw [show 16*n = 4*(4*n) by omega,pow_mul,iw,one_pow]
    rw [h _ pow,← Nat.mod_add_div k 4,e,pow_add,pow_mul,iw,one_pow,mul_one,pow_one]
  let z : ℂ := (Real.pi : ℂ) * m / (8*n)
  have hz : Complex.exp (z * Complex.I) ^ (16*n) = 1 := by
    rw [← Complex.exp_nat_mul]
    have eq : ((16*n:ℕ):ℂ)*(z*Complex.I) = (m:ℂ)*(2*Real.pi*Complex.I) := by
      dsimp [z]
      push_cast
      field_simp
      ring
    rw [eq,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow]
  have eq : (Real.pi:ℝ)*((k:ℂ)*m)/(8*n) = k*z := by dsimp [z];ring
  unfold sine
  push_cast
  rw [eq]
  change σ (Complex.sin z) = _
  rw [Complex.sin,Complex.sin,neg_mul,Complex.exp_neg,map_div₀,map_mul,map_sub,map_inv₀,
    hi,h _ hz,map_ofNat,← Complex.exp_nat_mul,neg_mul,Complex.exp_neg,mul_assoc]

include hn in
theorem change_sine (h : onRoots σ n (9+8*n)) (m : ℕ) :
    σ (sine n m) = (changed n m : ℂ) := by
  rw [substitute hn σ (by omega) h m]
  have hn' : (n:ℝ) ≠ 0 := by positivity
  apply congrArg Complex.ofReal
  unfold sine changed
  push_cast
  have eq : (Real.pi:ℝ) * ((9 + 8*n) * m) / (8*n) =
      (Real.pi:ℝ) * (9*m) / (8*n) + m * (Real.pi:ℝ) := by
    field_simp
  rw [eq,Real.sin_add_nat_mul_pi]

local instance : Fintype ((T).LevelGroup (K)) := (T).groupFintype (K)

def prefactor : ℝ :=
  (2 : ℝ)^(T).positiveCount / Real.sqrt (Fintype.card ((T).LevelGroup (K)))

theorem prefactor_pos : 0 < prefactor hn :=
  div_pos (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast (Fintype.card_pos (α := (T).LevelGroup (K)))))

theorem vacuum_eq :
    (T).vacuumEntry (K) (V) = prefactor hn *
      ((∏ i ∈ Finset.range n, sine n (2*i+1)) *
      ∏ i : Fin n, ∏ j ∈ Finset.range (2*(n-1-i.val)), sine n (2*(j+1))) := by
  have sh : (T).shiftedLevel (K) = 4*n := by
    rw [shiftedLevel,dualCoxeter_B]
    omega
  rw [vacuumEntry,sh,vacuum_product hn _ (fun x => Real.sin (Real.pi*x/((4*n:ℕ):ℝ)))]
  unfold prefactor sine
  push_cast
  congr 1
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i _
    congr 1
    ring
  · apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ring

theorem square_fixed {x : ℂ} {m : ℕ} (h : x^2 = m) : σ (σ x) = x := by
  have eq : (σ x)^2 = x^2 := by rw [← map_pow,h,map_natCast]
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ eq with e|e
  · rw [e,e]
  · rw [e,map_neg,e,neg_neg]

theorem prefactor_fixed : (σ.trans σ) (prefactor hn : ℂ) = (prefactor hn : ℂ) := by
  unfold prefactor
  push_cast
  rw [map_div₀,map_pow,map_ofNat]
  congr 1
  apply square_fixed σ (m := Fintype.card ((T).LevelGroup (K)))
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]

theorem vacuum_moved {t : ℕ} (eq : n = 18*t+5) (h : onRoots (σ.trans σ) n (9+8*n)) :
    ∃ x : ℝ, x < 0 ∧ (σ.trans σ) ((T).vacuumEntry (K) (V) : ℂ) = x := by
  refine ⟨prefactor hn * ((∏ i ∈ Finset.range n, changed n (2*i+1)) *
    ∏ i : Fin n, ∏ j ∈ Finset.range (2*(n-1-i.val)), changed n (2*(j+1))),?_,?_⟩
  · exact mul_neg_of_pos_of_neg (prefactor_pos hn) (mul_neg_of_neg_of_pos
      (short_neg eq) (Finset.prod_pos fun i _ => long_pos eq i))
  · rw [vacuum_eq]
    simp only [Complex.ofReal_mul,Complex.ofReal_prod,map_mul,map_prod,prefactor_fixed,
      change_sine hn _ h]

theorem vacuum_fixed (h : onRoots (σ.trans σ) n 1) :
    (σ.trans σ) ((T).vacuumEntry (K) (V) : ℂ) = ((T).vacuumEntry (K) (V) : ℂ) := by
  rw [vacuum_eq]
  simp only [Complex.ofReal_mul,Complex.ofReal_prod,map_mul,map_prod,prefactor_fixed,
    substitute hn _ (by decide : 1%4=1) h,one_mul]

end CatLib.WZW.TypeB
