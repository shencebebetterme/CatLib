/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:50:56 +08:00
-/
module

public import Mathlib.RingTheory.Smooth.Field
public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Basic.Complex.Basic

/-! # Detecting algebraicity of a complex number by derivations

For a transcendental element x, send x to x + ε in the dual numbers.
Formal smoothness over the polynomial subalgebra extends this map to
the whole field with prescribed reduction modulo ε.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Polynomial IntermediateField TrivSqZeroExt
open scoped IntermediateField.algebraAdjoinAdjoin

section Extension
variable {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]

private theorem smooth_field (L : Type) [Field L] (K : Type) [Field K] [CharZero K] [Algebra K L] :
    Algebra.FormallySmooth K L := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis K L
  have := h.isAlgebraic_field
  exact .of_algebraicIndependent_of_isSeparable h.1

private theorem smooth_adjoin (x : L) : Algebra.FormallySmooth (Algebra.adjoin k {x}) L := by
  have : Algebra.FormallySmooth (Algebra.adjoin k {x}) k⟮x⟯ :=
    .of_isLocalization (nonZeroDivisors _)
  have := smooth_field L k⟮x⟯
  exact .comp _ k⟮x⟯ _

private abbrev Dual (L : Type) [Field L] := TrivSqZeroExt L L

/-- Formal smoothness extends the first order displacement of a transcendental
element while fixing the entire base field. -/
theorem field_derivation {x : L} (h : Transcendental k x) :
    ∃ D : Derivation ℤ L L, D x = 1 ∧ ∀ z : k, D (algebraMap k L z) = 0 := by
  let A := Algebra.adjoin k ({x} : Set L)
  let e := Polynomial.algEquivOfTranscendental k x h
  let a : Dual L := inl x + inr 1
  let f : A →ₐ[k] Dual L := (aeval a).comp e.symm.toAlgHom
  have ef (q : k[X]) : f (e q) = aeval a q := by
    change aeval a (e.symm (e q)) = _
    rw [e.symm_apply_apply]
  have red (p : A) : (f p).fst = p.val := by
    obtain ⟨q,rfl⟩ := e.surjective p
    have t : (fstHom k L L).comp (aeval a) = aeval x := by
      ext
      simp [a]
    rw [ef]
    change ((fstHom k L L).comp (aeval a)) q = _
    rw [t]
    have eq : A.val.comp e.toAlgHom = aeval x := by ext; simp [e,A]
    exact (DFunLike.congr_fun eq q).symm
  let _ : Algebra A (Dual L) := f.toRingHom.toAlgebra
  let g : Dual L →ₐ[A] L := {
    __ := (fstHom k L L).toRingHom
    commutes' := red }
  have nil : IsNilpotent (RingHom.ker g) := by
    refine ⟨2,?_⟩
    refine (pow_two (RingHom.ker g)).trans ?_
    apply bot_unique
    apply Ideal.mul_le.mpr
    intro y hy z hz
    change y.fst = 0 at hy
    change z.fst = 0 at hz
    change y*z = 0
    apply TrivSqZeroExt.ext <;> simp [hy,hz]
  have surj : Function.Surjective g := fst_surjective
  have : Algebra.FormallySmooth A L := smooth_adjoin x
  let l := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id A L) g surj nil
  have hl (y : L) : (l y).fst = y :=
    Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id A L) g surj nil y
  let d : L →+ L := {
    toFun y := (l y).snd
    map_add' y z := by rw [map_add,snd_add]
    map_zero' := by rw [map_zero,snd_zero] }
  have prod (y z : L) : d.toIntLinearMap (y*z) =
      y • d.toIntLinearMap z + z • d.toIntLinearMap y := by
    change (l (y*z)).snd = y • (l z).snd + z • (l y).snd
    rw [map_mul,snd_mul,hl,hl]
    change y * (l z).snd + (l y).snd * z = y * (l z).snd + z * (l y).snd
    rw [mul_comm _ z]
  have const (z : k) : l (algebraMap k L z) = inl (algebraMap k L z) := by
    have hc : algebraMap k L z = algebraMap A L (algebraMap k A z) := by
      exact (IsScalarTower.algebraMap_apply k A L z)
    rw [hc,l.commutes]
    change f (algebraMap k A z) = inl _
    rw [f.commutes,← hc]
    rfl
  refine ⟨Derivation.mk' d.toIntLinearMap prod,?_,fun z => ?_⟩
  case refine_2 =>
    change (l _).snd = 0
    rw [const,snd_inl]
  change (l x).snd = 1
  have hx : l x = a := by
    have u : algebraMap A L (e X) = x := by
      change (e X).val = x
      rw [algEquivOfTranscendental_apply_X]
    exact (congrArg l u.symm).trans ((l.commutes (e X)).trans ((ef X).trans (aeval_X a)))
  rw [hx]
  simp [a]

end Extension

theorem transcendental_derivation {x : ℂ} (h : Transcendental ℚ x) :
    ∃ D : Derivation ℤ ℂ ℂ, D x = 1 := by
  obtain ⟨D,hD,_⟩ := field_derivation h
  exact ⟨D,hD⟩

theorem algebraic_of_derivations (x : ℂ) (h : ∀ D : Derivation ℤ ℂ ℂ, D x = 0) :
    IsAlgebraic ℚ x := by
  by_contra ne
  obtain ⟨D,e⟩ := transcendental_derivation ne
  exact zero_ne_one ((h D).symm.trans e)

end CatLib.Frobenius.External
