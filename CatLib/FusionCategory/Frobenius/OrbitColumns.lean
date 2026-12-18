/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:13:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CrossPrime
public import CatLib.FusionCategory.Frobenius.PairContent
public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Testing the orbit using columns of the integral commutant

The equations may use different intertwiners and different excluded
labels. For right multiplication the columns read off coefficients of
mixed products, including constituents outside the acting stage.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter BalancedCover IntrinsicSphericalization Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "k" => orbitIndex (B)
local notation "M" => signedCoefficient C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "δ" => fusionDualClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := C) ℂ

namespace SignedElimination

theorem Row.gcd {V : Set I} {r : I → ℤ} {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (rows : ∀ i, Row V (f i • r)) : Row V (univ.gcd f • r) := by
  obtain ⟨g,e⟩ := univ.gcd_eq_sum_mul f
  rw [e,Finset.sum_smul]
  refine Row.sum _ _ fun i _ => ?_
  rw [mul_comm,mul_smul]
  exact (rows i).smul _

theorem Row.column {V : Set I} {n : ℕ} {x a : I} {F : I → I → ℤ}
    (hf : Cross.Intertwiner n F) (ha : a ∈ piece C n x) (out : a ∉ V) :
    Row V (fun i => if i ∈ piece C n x then F i a else 0) := by
  have h := Row.compress x (Row.missing out) hf (by
    intro j hj
    by_cases e : j = a
    · exact e.symm ▸ ha
    exact (hj (Pi.single_eq_of_ne e _)).elim)
  have eq : Cross.compress n x F (Pi.single a 1) =
      fun i => if i ∈ piece C n x then F i a else 0 := by
    ext i
    simp [Cross.compress,Pi.single_apply,ite_mul]
  rwa [eq] at h

/-- Each row of the minor can come from a separate integral intertwiner. -/
theorem column_minor {V : Set I} {n : ℕ} {x : I} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e a : ι → I) (F : ι → I → I → ℤ)
    (inside : ∀ i, e i ∈ piece C n x) (cover : piece C n x ∩ V ⊆ Set.range e)
    (source : ∀ i, a i ∈ piece C n x ∧ a i ∉ V) (comm : ∀ i, Cross.Intertwiner n (F i))
    (b : ι) :
    Row V ((Matrix.of (fun i j => F i (e j) (a i))).det • Pi.single (e b) 1) := by
  let r (i : ι) (j : I) := if j ∈ piece C n x then F i j (a i) else 0
  have rows (i : ι) : Row V (r i) := Row.column (comm i) (source i).1 (source i).2
  have supp (i : ι) (j : I) (hj : j ∈ V) (nz : r i j ≠ 0) : j ∈ Set.range e := by
    refine cover ⟨?_,hj⟩
    by_contra h
    simp [r,h] at nz
  simpa only [r,inside,ite_true] using minor e r rows supp b

/-- A gcd of minors, with a second index from an arbitrary orbit. -/
theorem of_columns (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x y z : I) (n m : ℕ)
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (e : ι → I) (a : κ → ι → I) (F : κ → ι → I → I → ℤ)
    (inside : ∀ i, e i ∈ piece C n y) (cover : piece C n y ∩ bad C x ⊆ Set.range e)
    (source : ∀ b i, a b i ∈ piece C n y ∧ IsIntegral ℤ (d (a b i) / d x))
    (comm : ∀ b i, Cross.Intertwiner n (F b i))
    (dv : (univ.gcd fun b => (Matrix.of (fun i j => F b i (e j) (a b i))).det)^2 ∣
      (k y n : ℤ) * k z m) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  apply of_certificates
  intro l prime
  refine ⟨1,⟨n,m,y,z,?_⟩,fun h =>
    (Nat.prime_iff_prime_int.mp prime).not_isUnit (isUnit_of_dvd_one h)⟩
  intro j hj
  obtain ⟨i,rfl⟩ := cover hj
  rw [one_mul]
  exact ⟨_,dv,Row.gcd _ (fun b => column_minor e (a b) (F b) inside cover
    (fun t => ⟨(source b t).1,fun h => h (source b t).2⟩) (comm b) i)⟩

/-- Isolate the only survivor in a left orbit, using every right multiplier. -/
theorem Row.mixed {V : Set I} {n : ℕ} {x y a : I} (ha : a ∈ piece C n x) (out : a ∉ V)
    (hy : y ∈ piece C n x) (only : ∀ i ∈ piece C n x, i ∈ V → i = y) :
    Row V (PairBlock.signedContent y a • Pi.single y 1) := by
  apply Row.gcd
  intro z
  have r := Row.column (Cross.right_intertwiner n z) ha out
  have h := r.isolate (y := y) fun i hi ne => ite_eq_right fun m => ne (only i m hi)
  rwa [ite_eq_left hy,← signed_transpose C y] at h

end SignedElimination
end CatLib.Frobenius.Tower
