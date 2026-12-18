/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:13:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicMinor

/-! # A repeated constituent is necessary in each mixing action -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
local notation "d" => IntrinsicSphericalization.simpleDimension C
variable (p : PivotalStructure C) (hs : p.IsSpherical) {i : SimpleClass C}
local notation "δ" => fun j : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep j)

theorem Triple.large_minor (h : Triple (n+1) x y z) (test : Test V l) (out : x ∉ V)
    (two : g = 2) (ha : a ∈ T (n+1)) (ne : cyclicMinor a x y z ≠ 0) :
    3 ≤ |cyclicMinor a x y z| := by
  by_contra! lt
  apply (Nat.prime_iff_prime_int.mp test.prime).not_dvd_one
  apply h.cyclic_dvd test out ha
  rw [one_mul,two]
  rw [abs_lt] at lt
  generalize cyclicMinor a x y z = m at *
  have cases : m = -2 ∨ m = -1 ∨ m = 1 ∨ m = 2 := by omega
  rcases cases with e|e|e|e <;> rw [e] <;> norm_num

theorem Triple.repeated (h : Triple (n+1) x y z) (test : Test V l) (out : x ∉ V)
    (two : g = 2) (ha : a ∈ T (n+1)) (ne : cyclicMinor a x y z ≠ 0) :
    ∃ j ∈ piece C (n+1) x, ∃ k ∈ piece C (n+1) x, 2 ≤ N a.rep j.rep k.rep := by
  have large := h.large_minor test out two ha ne
  by_contra! small
  have bd (i j : Fin 3) : 0 ≤ product a (h.labels i) (h.labels j) ∧
      product a (h.labels i) (h.labels j) ≤ 1 := by
    have := small _ (h.mem i) _ (h.mem j)
    unfold product
    omega
  have u := bd 0 1
  have v := bd 0 2
  have b := bd 1 1
  have c := bd 2 2
  have e := bd 2 1
  have f := bd 1 2
  simp only [show h.labels 0 = x from rfl,show h.labels 1 = y from rfl,
    show h.labels 2 = z from rfl] at u v b c e f
  rw [← not_lt,abs_lt] at large
  simp only [cyclicMinor,secondRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at large
  rcases (show product a x y = 0 ∨ product a x y = 1 by omega) with r|r <;>
    rcases (show product a x z = 0 ∨ product a x z = 1 by omega) with s|s <;>
    simp only [r,s,zero_mul,one_mul] at large <;> omega

include hs in
theorem of_binary_triple (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep)
    (motion : DyadicMotion (d i ^ 2)) (two : g = 2) (h : Triple (n+1) x y z)
    (ha : a ∈ T (n+1)) (mix : h.Mixes a)
    (binary : ∀ j ∈ piece C (n+1) x, ∀ k ∈ piece C (n+1) x, N a.rep j.rep k.rep ≤ 1) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨q,t⟩ := common_prime hw
  obtain ⟨j,hj,k,hk,large⟩ := h.repeated t (fun h => h hx) two ha (h.cyclic_ne p hs motion ha mix)
  exact large.not_gt (Nat.lt_succ_of_le (binary j hj k hk))

end PrimeOrbit
end CatLib.Frobenius.Tower
