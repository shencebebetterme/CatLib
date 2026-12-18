/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:17:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleConstraints
public import CatLib.FusionCategory.Frobenius.CubicPair

/-! # A small actor in every adjoint stage

When a product contains both factors, they persist through the entire
tower. In particular the even level-five table excludes a missing
three-label orbit in the degree-two reduction, at every prime.
-/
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
local notation "f" => Perron.f

theorem both_factors (left : (B).Occurs a b a) (right : (B).Occurs a b b) (n : ℕ) :
    a ∈ T n ∧ b ∈ T n := by
  induction n with
  | zero => exact ⟨Set.mem_univ _,Set.mem_univ _⟩
  | succ n ih =>
    refine ⟨BasedRingData.Generated.of_mem ⟨b,ih.2,((B).occurs_right_dual ..).mp right⟩,
      BasedRingData.Generated.of_mem ⟨(B).dual a,(closed_stage (B) n).dual ih.1,?_⟩⟩
    rw [(B).dual_involutive]
    exact ((B).occurs_left_dual ..).mp left

theorem CubicPair.stage (pair : CubicPair a b) (n : ℕ) : a ∈ T n ∧ b ∈ T n := by
  have pos (j : I) (hj : 0 < product a b j) : (B).Occurs a b j := by
    apply (Perron.occurs ..).mpr
    unfold Perron.N
    unfold product at hj
    exact_mod_cast hj.ne'
  have nn (i j : I) : 0 ≤ single i j := by simp [single,Pi.single_apply]; split <;> norm_num
  apply both_factors
  · apply pos
    rw [pair.2,Pi.add_apply]
    exact add_pos_of_pos_of_nonneg (by simp [single]) (nn b a)
  apply pos
  rw [pair.2,Pi.add_apply]
  exact add_pos_of_nonneg_of_pos (nn a b) (by simp [single])

theorem CubicPair.small (pair : CubicPair a b) : 1 < f b ∧ f b < 2 := by
  have ev (i j : I) : value f (product i j) = f i * f j := by
    simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast,Perron.N]
      using Perron.row i j
  have u := ev b b
  have v := ev a b
  have unit : f (fusionUnitClass (C := C) ℂ) = 1 := by
    rw [Perron.f,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit]
  rw [pair.1,map_add,value_single,value_single,unit] at u
  rw [pair.2,map_add,value_single,value_single] at v
  have poly : f b^3 - f b^2 - 2*f b + 1 = 0 := by linear_combination (1-f b)*u - v
  constructor
  · nlinarith [Perron.pos a,Perron.pos b]
  by_contra! high
  nlinarith [mul_nonneg (sub_nonneg.mpr high) (show 0 ≤ f b ^ 2 + f b from
    add_nonneg (sq_nonneg _) (Perron.pos b).le)]

include hs in
theorem Test.no_cubic (test : Test V l) (motion : DyadicMotion (d i ^ 2))
    (two : g = 2) (out : x ∉ V) (h : Triple (n+1) x y z) : ¬ CubicPair a b := by
  intro pair
  obtain ⟨lo,hi⟩ := pair.small
  rcases ((Test.actions p hs test motion two).2 n x y z h).2 b (pair.stage _).2 with
    ⟨_,m,e⟩|⟨_,_,_,big⟩
  · rw [e] at lo hi
    have u : 1 < m := by exact_mod_cast lo
    have v : m < 2 := by exact_mod_cast hi
    omega
  nlinarith [(big out).2.1]

include hs in
theorem of_cubic_triple (s : ∀ j : I, j.rep ≅ (doubleDual C).obj j.rep)
    (motion : DyadicMotion (d i ^ 2)) (two : g = 2) (h : Triple (n+1) x y z)
    (pair : CubicPair a b) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,r,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨q,t⟩ := common_prime hw
  exact Test.no_cubic p hs t motion two (fun e => e hx) h pair

end PrimeOrbit
end CatLib.Frobenius.Tower
