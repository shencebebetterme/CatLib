/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:07:51 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GaloisTrace
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Data.Nat.ModEq

/-! # Traces of two operators of coprime periods

If a nonzero integer multiple of one trace equals the other, the first
trace is an integer. We work over any algebraically closed field of
characteristic zero by lifting the eigenvalues to its algebraic numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.PeriodicTrace
open Polynomial Module
set_option backward.isDefEq.respectTransparency false

section Arithmetic
variable (F : Type*) [Field F] [CharZero F] [IsAlgClosure ℚ F] {m n : ℕ} [NeZero m] [NeZero n]

theorem power {a : ℕ} (c : a.Coprime m) :
    ∃ σ : F ≃ₐ[ℚ] F, ∀ x : F, x ^ m = 1 → σ x = x ^ a := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  have e := (cyclotomic_eq_minpoly_rat hw (NeZero.pos m)).symm.trans
    (cyclotomic_eq_minpoly_rat (hw.pow_of_coprime a c) (NeZero.pos m))
  obtain ⟨σ,hσ⟩ := minpoly.exists_algEquiv_of_root'
    ((hw.isIntegral (NeZero.pos m)).tower_top (A := ℚ)).isAlgebraic
      (by rw [e]; exact minpoly.aeval ℚ (w ^ a) : aeval (w ^ a) (minpoly ℚ w) = 0)
  refine ⟨σ,fun x hx => ?_⟩
  obtain ⟨i,_,rfl⟩ := hw.eq_pow_of_pow_eq_one hx
  rw [map_pow,hσ,pow_right_comm]

theorem separate (co : m.Coprime n) (σ : F ≃ₐ[ℚ] F) :
    ∃ τ : F ≃ₐ[ℚ] F, (∀ x : F, x ^ m = 1 → τ x = σ x) ∧
      ∀ y : F, y ^ n = 1 → τ y = y := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨w,hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F m
  have hs := hw.map_of_injective σ.injective
  obtain ⟨a,_,e⟩ := hw.eq_pow_of_pow_eq_one hs.pow_eq_one
  have ca := (hw.pow_iff_coprime (NeZero.pos m) a).mp (e.symm ▸ hs)
  let t := Nat.chineseRemainder co a 1
  have ct : t.val.Coprime (m*n) := Nat.Coprime.mul_right
    (t.property.1.gcd_eq.trans ca) (t.property.2.gcd_eq.trans (Nat.gcd_one_left _))
  obtain ⟨τ,hτ⟩ := power F ct
  refine ⟨τ,?_,?_⟩
  · intro x hx
    rw [hτ x (by rw [pow_mul,hx,one_pow]),pow_eq_pow_of_modEq t.property.1 hx]
    obtain ⟨i,_,rfl⟩ := hw.eq_pow_of_pow_eq_one hx
    rw [map_pow,← e,pow_right_comm]
  · intro y hy
    rw [hτ y (by rw [Nat.mul_comm,pow_mul,hy,one_pow]),pow_eq_pow_of_modEq t.property.2 hy,pow_one]

theorem integer {x : F} (h : IsIntegral ℤ x) (fix : ∀ σ : F ≃ₐ[ℚ] F, σ x = x) :
    ∃ z : ℤ, (z : F) = x := by
  obtain ⟨q,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr fix
  obtain ⟨z,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (B := F)).mp h)
  exact ⟨z,by simp⟩

end Arithmetic

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {m : ℕ} [NeZero m] (T : End k V) (ht : T ^ m = 1)

local notation "Ω" => algebraicClosure ℚ k

include ht in
theorem lift :
    ∃ z : Fin (finrank k V) → (Ω), (∀ i, z i ^ m = 1) ∧
      ∀ a : ℕ, LinearMap.trace k V (T ^ a) = (Ω).val (∑ i, z i ^ a) := by
  obtain ⟨x,hx,tr⟩ := finite_order_trace_spectrum T ht
  have h (i) : IsIntegral ℤ (x i) := IsIntegral.of_pow (NeZero.pos m)
    (by rw [hx]; exact isIntegral_one)
  refine ⟨fun i => ⟨x i,mem_algebraicClosure_iff'.mpr ((h i).tower_top (A := ℚ))⟩,
    fun i => Subtype.ext (hx i),fun a => ?_⟩
  rw [tr,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow]
  rfl

include ht in
theorem rational_power {a b : ℕ} (c : a.Coprime m) (h : LinearMap.trace k V T = b) :
    LinearMap.trace k V (T ^ a) = b := by
  obtain ⟨z,hz,tr⟩ := lift T ht
  obtain ⟨σ,hσ⟩ := power (Ω) c
  have e : ∑ i, z i = (b : (Ω)) := by
    apply (show Function.Injective (Ω).val from Subtype.val_injective)
    simpa only [pow_one,h,map_natCast] using (tr 1).symm
  rw [tr,← Finset.sum_congr rfl (fun i _ => hσ _ (hz i)),← map_sum,e,map_natCast,map_natCast]

include ht in
theorem coprime {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    {n : ℕ} [NeZero n] (U : End k W) (hu : U ^ n = 1) (co : m.Coprime n)
    {d : ℕ} (hd : (d : k) ≠ 0) (eq : (d : k) * LinearMap.trace k V T = LinearMap.trace k W U) :
    ∃ a : ℤ, (a : k) = LinearMap.trace k V T := by
  obtain ⟨x,hx,tr⟩ := lift T ht
  obtain ⟨y,hy,ts⟩ := lift U hu
  have e : LinearMap.trace k V T = (Ω).val (∑ i, x i) := by simpa only [pow_one] using tr 1
  have f : LinearMap.trace k W U = (Ω).val (∑ i, y i) := by simpa only [pow_one] using ts 1
  have rel : (d : (Ω)) * (∑ i, x i) = ∑ i, y i := by
    apply (show Function.Injective (Ω).val from Subtype.val_injective)
    rw [map_mul,map_natCast,← e,← f,eq]
  have int : IsIntegral ℤ (∑ i, x i) := IsIntegral.sum _ fun i _ =>
    IsIntegral.of_pow (NeZero.pos m) (by rw [hx]; exact isIntegral_one)
  have fixed (σ : (Ω) ≃ₐ[ℚ] (Ω)) : σ (∑ i, x i) = ∑ i, x i := by
    obtain ⟨τ,hτ,gτ⟩ := separate (Ω) co σ
    apply mul_left_cancel₀ (show (d : (Ω)) ≠ 0 by exact_mod_cast (Nat.cast_ne_zero.mp hd))
    rw [map_sum,← Finset.sum_congr rfl (fun i _ => hτ _ (hx i)),← map_sum,
      ← map_natCast τ d,← map_mul,rel,map_sum,Finset.sum_congr rfl (fun i _ => gτ _ (hy i))]
    rw [map_natCast,rel]
  obtain ⟨a,ha⟩ := integer (Ω) int fixed
  exact ⟨a, by rw [e,← ha,map_intCast]⟩

end CatLib.PeriodicTrace
