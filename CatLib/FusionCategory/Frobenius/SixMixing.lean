/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:21:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SharpSix
public import CatLib.FusionCategory.Frobenius.IndicatorPrime

/-! # Every mixing actor on a surviving six-label orbit must repeat -/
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

local notation "G" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {g : SimpleClass C}

def ActorMinors (V : Set I) (l : ℕ) : Prop :=
  ∀ a : I, ∀ h : FibonacciLoop a, ∀ n x, x ∉ V →
    (univ.filter (· ∈ piece C (n+1) x)).card = 6 →
    6 ≤ finrank ℚ (orbitSpan (n+1) x) →
    ∃ i j r, ∃ F : Frame h (n+1) x i j r, i ∉ V ∧
      ∀ b ∈ T (n+1), ¬ WithinPairs h (n+1) x b →
        DyadicMotion (d b ^ 2) ∧ F.det b ≠ (0,0) ∧
        (∀ q : ℤ, Golden.clearsWith (F.det b) q → (l : ℤ) ∣ q) ∧
        Repeats (n+1) x b ∧ 19/8 < Perron.f b

include hs in
theorem actor_minors (motion : DyadicMotion (d g ^ 2)) (two : G = 2)
    (test : Test V l) (k : ReductionKernel s V Q) (res : Residue.LocalCharacter V l) :
    ActorMinors V l := by
  intro a h n u out six span
  obtain ⟨i,j,r,F,miss⟩ := choose_frame h test out six
  refine ⟨i,j,r,F,miss,fun b hb cross => ?_⟩
  have full := six.trans_le span
  have deg := degree_two p hs h k test out six span
  obtain ⟨σ,move⟩ := moving_actor_powers motion
  have moving : DyadicMotion (d b ^ 2) :=
    ⟨σ^2,fun j e => cross (within_pairs p hs h full deg
      ((fixed_square p hs h deg (by decide : Nat.Prime 3) six full σ (move _) hb j).mp e))⟩
  have div (q : ℤ) (clear : Golden.clearsWith (F.det b) q) : (l : ℤ) ∣ q := by
    obtain ⟨A,c,fin,w,hw,rfl,units⟩ := res
    exact F.prime_dvd p hs full two hw units (not_not.mp miss) hb clear
  refine ⟨moving,F.det_ne p hs full hb moving,div,
    (F.repeat_of_prime p hs full hb moving test.prime div).1,?_⟩
  by_contra! small
  apply (Nat.prime_iff_prime_int.mp test.prime).not_dvd_one
  apply div
  simpa only [Golden.clearsWith,Golden.clears,one_mul] using F.clear_of_small p hs full hb moving small

include hs in
theorem minors_of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (motion : DyadicMotion (d g ^ 2)) (two : G = 2)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ Test V l ∧ ActorMinors V l := by
  obtain ⟨A,c,f,w,Q,hw,_,hx,k⟩ := Residue.common_kernel p hs s x fail
  obtain ⟨q,test,_,units⟩ := common_prime_with_socle hw
  exact ⟨{i | w i ≠ 0},q,fun hit => hit hx,test,
    actor_minors p hs motion two test k ⟨A,c,f,w,hw,rfl,units⟩⟩

include hs in
theorem of_binary_six (h : FibonacciLoop a)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (motion : DyadicMotion (d g ^ 2)) (two : G = 2)
    (six : (univ.filter (· ∈ piece C (n+1) x)).card = 6)
    (span : 6 ≤ finrank ℚ (orbitSpan (n+1) x))
    (hb : b ∈ T (n+1)) (cross : ¬ WithinPairs h (n+1) x b)
    (binary : ¬ Repeats (n+1) x b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,_,test⟩ := minors_of_failure p hs s motion two fail
  obtain ⟨_,_,_,_,_,all⟩ := test a h n x out six span
  exact binary (all b hb cross).2.2.2.1

include hs in
theorem of_small_six (h : FibonacciLoop a)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (motion : DyadicMotion (d g ^ 2)) (two : G = 2)
    (six : (univ.filter (· ∈ piece C (n+1) x)).card = 6)
    (span : 6 ≤ finrank ℚ (orbitSpan (n+1) x))
    (hb : b ∈ T (n+1)) (cross : ¬ WithinPairs h (n+1) x b)
    (small : Perron.f b ≤ 19/8) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,out,_,test⟩ := minors_of_failure p hs s motion two fail
  obtain ⟨_,_,_,_,_,all⟩ := test a h n x out six span
  exact small.not_gt (all b hb cross).2.2.2.2

end OrbitDegree
end CatLib.Frobenius.Tower
