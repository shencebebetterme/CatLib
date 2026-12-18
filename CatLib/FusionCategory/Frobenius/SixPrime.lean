/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:19:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrameDeterminant
public import CatLib.FusionCategory.Frobenius.RepeatedPerron

/-! # The common prime after removing the grading and Fibonacci factors -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open DeligneExchange
local notation "M" => simpleFusionMatrix ℂ
local notation "e₀" => fusionUnitClass (C := C) ℂ
open PrimeOrbit
variable {V : Set (SimpleClass C)} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}
  {Q : Submodule ℤ ℂ} {l m : ℕ}
variable {i j r : SimpleClass C}
local notation "P" => product

namespace Golden

def clearsWith (a : Coeff) (m : ℤ) : Prop :=
  norm a ≠ 0 ∧ norm a ∣ m * (4*a.1 + 2*a.2) ∧ norm a ∣ m * (2*a.1 - 4*a.2)

theorem scaled {R : Type} [CommRing R] {a : Coeff} {m : ℤ} (h : clearsWith a m)
    {t : R} (eq : t^2 = 1+t) : ev t a ∣ m * (2 * (1+t^2)) := by
  obtain ⟨nz,⟨i,hi⟩,⟨j,hj⟩⟩ := h
  have f : a.1*i+a.2*j = 4*m := by
    apply mul_left_cancel₀ nz
    unfold norm at *
    linear_combination -a.1*hi - a.2*hj
  have g : a.1*j+a.2*i+a.2*j = 2*m := by
    apply mul_left_cancel₀ nz
    unfold norm at *
    linear_combination -a.2*hi - (a.1+a.2)*hj
  refine ⟨ev t (i,j),?_⟩
  rw [← ev_mul eq,show mul a (i,j) = (4*m,2*m) from Prod.ext f g]
  simp [ev,eq]
  ring

end Golden

variable {h : FibonacciLoop a}
variable {R : Type} [CommRing R] {w : SimpleClass C → R}
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)

include hs in
theorem Frame.prime_dvd (F : Frame h (n+1) x i j r)
    (full : (univ.filter (· ∈ piece C (n+1) x)).card ≤ finrank ℚ (orbitSpan (n+1) x))
    (two : g = 2) (hw : FiniteCharacter w)
    (units : ∀ m : ℤ, ¬ (l : ℤ) ∣ m → IsUnit (m : R)) (out : w i = 0)
    (hb : b ∈ T (n+1)) {q : ℤ} (clear : Golden.clearsWith (F.det b) q) : (l : ℤ) ∣ q := by
  have mul : Multiplicative w := value_product hw
  obtain ⟨ey,ez⟩ := F.kills p hs full hb mul hw.unit out
  have eq := fib_poly h mul hw.unit
  obtain ⟨c,hc⟩ := Golden.scaled clear eq
  have protect := hw.orbits n x
  rw [two,Nat.cast_ofNat,F.mass_eq mul,out,zero_pow (by decide : 2 ≠ 0),zero_add,← mul_assoc] at protect
  by_contra no
  apply protect
  apply (units q no).mul_left_cancel
  rw [mul_zero,← mul_assoc,hc]
  linear_combination c*w j*ey + c*w r*ez

def Repeats (n : ℕ) (x b : I) : Prop :=
  ∃ u ∈ piece C n x, ∃ v ∈ piece C n x, 2 ≤ N b.rep u.rep v.rep

include hs in
theorem Frame.repeat_of_prime (F : Frame h n x i j r)
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x))
    (hb : b ∈ T n) (motion : DyadicMotion (d b ^ 2)) (prime : l.Prime)
    (div : ∀ q : ℤ, Golden.clearsWith (F.det b) q → (l : ℤ) ∣ q) :
    Repeats n x b ∧ 5 < Perron.f b ^ 2 := by
  have rep : Repeats n x b := by
    by_contra no
    unfold Repeats at no
    push Not at no
    have clear := F.thin_det p hs full hb motion (fun y hy z hz => by
      have e := no y hy z hz
      unfold product
      omega)
    apply (Nat.prime_iff_prime_int.mp prime).not_dvd_one
    apply div
    simpa only [Golden.clearsWith,Golden.clears,one_mul] using clear
  refine ⟨rep,?_⟩
  obtain ⟨u,_,v,_,high⟩ := rep
  apply five_lt_of_repeated p hs _ high
  intro k
  rw [pivotal_square p hs]
  exact motion.nonnatural k

end OrbitDegree
end CatLib.Frobenius.Tower
