/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:46:15 +08:00
-/
module

public import CatLib.FusionCategory.Grading.Sylow
public import CatLib.FusionCategory.Dimension.WeakSimpleDivisibility

/-! # Simple dimensions in a nilpotent braided fusion category -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type 1} [CategoryTheory.Category.{0} C] [BraidedFusionCategory k C]
attribute [local instance] ClosedSimpleClasses.fusionCategory

theorem two_power_simple_dimension {a : ℕ}
    (size : fusionGlobalFPDim (C := C) k = ((2 ^ a : ℕ) : ℝ)) (i : SimpleClass C) :
    ∃ n : ℕ, fusionFPDim k i.rep = n ∨ fusionFPDim k i.rep = n * Real.sqrt 2 := by
  have weak : IsWeaklyIntegralFusion (C := C) k := ⟨(2 ^ a : ℕ),by rw [size,Int.cast_natCast]⟩
  obtain ⟨d,_,h⟩ := weak.simple_fpDim_sqrt k i.rep
  have dvd : d ∣ 2 ^ (a * 2) := by
    rw [pow_mul]
    exact simple_square_dvd_square_over size i (by rw [h,Real.sq_sqrt (by positivity)])
  obtain ⟨b,_,e⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dvd
  rw [h,e]
  rcases Nat.even_or_odd b with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · exact ⟨2^j,Or.inl (by rw [pow_add,Nat.cast_mul,← sq,Real.sqrt_sq (by positivity)])⟩
  · exact ⟨2^j,Or.inr (by
      rw [pow_succ,two_mul,pow_add,Nat.cast_mul,Nat.cast_mul,← sq,Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity),Nat.cast_ofNat])⟩

/-- DGNO, Corollary 6.13. A simple has integer dimension or the product
of an integer with √2. Only the Sylow 2-factor can contribute the radical. -/
theorem IsNilpotentFusion.simple_dimension (nil : IsNilpotentFusion C)
    (X : C) [Simple X] :
    ∃ n : ℕ, fusionFPDim k X = n ∨ fusionFPDim k X = n * Real.sqrt 2 := by
  let := SimpleClass.fintype k C
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  let N := (⊤ : ClosedSimpleClasses k C).natOrder
  let S := sylowFactor.{1,0,0} k nil p
  let T := sylowRest.{1,0,0} k nil p
  let := BraidedFusionCategory.ofExisting k S.Category
  have d : S.fpDim = ((2 ^ N.factorization 2 : ℕ) : ℝ) :=
    (natOrder_cast nil S).symm.trans (congrArg Nat.cast (sylow_order.{1,0,0} k nil p))
  have odd : Odd (ordCompl[2] N) := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two (natOrder_pos nil (⊤ : ClosedSimpleClasses k C)).ne'
      (even_iff_two_dvd.mp h))
  have o : Odd T.natOrder := (sylow_rest_order.{1,0,0} k nil p).symm ▸ odd
  have integral : IsIntegralFusion (C := T.Category) k :=
    isIntegralFusion_of_odd_globalFPDim k (n := T.natOrder) (by exact_mod_cast o)
      (by rw [Int.cast_natCast]; exact (natOrder_cast nil T).symm)
  obtain ⟨⟨i,j⟩,⟨hi,hj,⟨e⟩⟩,_⟩ :=
    (sylow_factorization.{1,0,0} k nil p).1.unique (SimpleClass.of X)
  let a := S.simpleEquiv.symm ⟨i,hi⟩
  let b := T.simpleEquiv.symm ⟨j,hj⟩
  obtain ⟨n,hn⟩ := two_power_simple_dimension k (C := S.Category) d a
  obtain ⟨m,_,hm⟩ := integral.exists_pos_nat b
  have eq : fusionFPDim k X = fusionFPDim k a.rep * m := by
    have f := S.underlyingRepIso a
    have g := T.underlyingRepIso b
    rw [show S.simpleEquiv a = ⟨i,hi⟩ from S.simpleEquiv.apply_symm_apply _] at f
    rw [show T.simpleEquiv b = ⟨j,hj⟩ from T.simpleEquiv.apply_symm_apply _] at g
    rw [← hm,S.fpDim_obj,T.fpDim_obj,← fusionFPDim_tensor]
    exact fusionFPDim_iso k ((SimpleClass.repOfIso X).symm ≪≫ e ≪≫ (f ⊗ᵢ g))
  refine ⟨n*m,?_⟩
  rw [eq,Nat.cast_mul]
  rcases hn with h | h
  · left; rw [h]
  · right; rw [h]; ring

end CatLib
