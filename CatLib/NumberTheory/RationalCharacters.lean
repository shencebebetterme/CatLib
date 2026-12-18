/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:38:20 +08:00
-/
module

public import CatLib.NumberTheory.CharacterSubfields
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-! # Rational centers from integral characters -/

@[expose] public section
noncomputable section
namespace CatLib.CharacterSubfields
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {A R Y : Type*} [Ring A] [Ring R] [Ring Y] [Algebra ℚ Y]

theorem denominator (x : ℚ ⊗[ℤ] A) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ a : A, (n : ℚ) • x = 1 ⊗ₜ[ℤ] a := by
  induction x with
  | tmul r a =>
    refine ⟨r.den, r.den_ne_zero, r.num • a, ?_⟩
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm, Rat.mul_den_eq_num,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one]
  | add x y hx hy =>
    obtain ⟨n, hn, a, ha⟩ := hx
    obtain ⟨m, hm, b, hb⟩ := hy
    refine ⟨n*m, mul_ne_zero hn hm, m • a + n • b, ?_⟩
    rw [Nat.cast_mul, smul_add, mul_smul, mul_smul, hb, smul_comm, ha,
      TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

def lift (f : A →+* Y) : ℚ ⊗[ℤ] A →ₐ[ℚ] Y :=
  Algebra.TensorProduct.lift (Algebra.ofId ℚ _) f.toIntAlgHom (fun z a => Algebra.commutes z (f a))

theorem lift_apply (f : A →+* Y) (r : ℚ) (a : A) : lift f (r ⊗ₜ[ℤ] a) = r • f a :=
  (Algebra.smul_def r (f a)).symm

theorem lift_injective (f : A →+* Y) (hf : Function.Injective f) :
    Function.Injective (lift f) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨n, hn, a, ha⟩ := denominator x
  have e := congrArg (lift f) ha
  rw [map_smul, hx, smul_zero, lift_apply, one_smul] at e
  rw [hf (e.symm.trans (map_zero f).symm), TensorProduct.tmul_zero] at ha
  exact (smul_eq_zero.mp ha).resolve_left (by exact_mod_cast hn)

def incl : R →+* ℚ ⊗[ℤ] R := Algebra.TensorProduct.includeRight.toRingHom

def centerMap : Subring.center R →+* Subalgebra.center ℚ (ℚ ⊗[ℤ] R) :=
  (incl.comp (Subring.center R).subtype).codRestrict _ fun a => by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    change x * (1 ⊗ₜ[ℤ] a.val) = (1 ⊗ₜ[ℤ] a.val) * x
    induction x with
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | tmul r b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, Subring.mem_center_iff.mp a.property b]

theorem center_surjective [Module.Free ℤ R] :
    Function.Surjective (lift (A := ↥(Subring.center R)) (Y := ↥(Subalgebra.center ℚ (ℚ ⊗[ℤ] R))) centerMap) := by
  intro x
  obtain ⟨n, hn, a, ha⟩ := denominator x.val
  have hi : Function.Injective (incl (R := R)) :=
    Algebra.TensorProduct.includeRight_injective (B := R)
      (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective)
  have h : a ∈ Subring.center R := by
    apply Subring.mem_center_iff.mpr
    intro b
    apply hi
    rw [map_mul, map_mul, show incl a = (n : ℚ) • x.val from ha.symm,
      mul_smul_comm, smul_mul_assoc, Subalgebra.mem_center_iff.mp x.property (incl b)]
  refine ⟨(n : ℚ)⁻¹ ⊗ₜ[ℤ] (⟨a,h⟩ : Subring.center R), ?_⟩
  rw [lift_apply, show centerMap (⟨a,h⟩ : Subring.center R) = (n : ℚ) • x from
    Subtype.ext ha.symm, inv_smul_smul₀ (by exact_mod_cast hn)]

theorem rational_decomposition [Module.Free ℤ R] [Module.Finite ℤ A]
    {K I : Type*} [Field K] [CharZero K] [Fintype I]
    (f : A →+* (I → K)) (sep : Function.Injective f)
    (q : A →+* Subring.center R)
    (sur : Function.Surjective (q.toAddMonoidHom.toIntLinearMap.baseChange ℚ)) :
    let B := Subalgebra.center ℚ (ℚ ⊗[ℤ] R)
    Finite (MaximalSpectrum B) ∧
    ∃ F : MaximalSpectrum B → IntermediateField ℚ K, Nonempty (B ≃ₐ[ℚ] ∀ i, F i) := by
  let : CommRing A := { ‹Ring A› with mul_comm := fun x y => sep (by rw [map_mul,map_mul,mul_comm]) }
  have : IsArtinianRing (ℚ ⊗[ℤ] A) := IsArtinianRing.of_finite ℚ _
  dsimp only
  refine decomposition (B := ↥(Subalgebra.center ℚ (ℚ ⊗[ℤ] R))) (lift f)
    (lift_injective f sep) (lift (Y := ↥(Subalgebra.center ℚ (ℚ ⊗[ℤ] R))) (centerMap.comp q)) ?_
  intro x
  obtain ⟨y, hy⟩ := center_surjective x
  obtain ⟨z, hz⟩ := sur y
  refine ⟨z, ?_⟩
  rw [← hy, ← hz]
  clear hz
  induction z with
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul r a => rw [lift_apply, LinearMap.baseChange_tmul, lift_apply]; rfl

end CatLib.CharacterSubfields
