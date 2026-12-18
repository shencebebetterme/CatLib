/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:52:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitProjector

/-! # Simultaneous finite-ring constraints on all the orbits

A failure in a spherical category produces an ordinary fusion character
in a finite commutative ring. Its values may vanish, but the global
dimension, every subcategory dimension, every orbit mass, and every
restriction from a central simple survive in the same ring. This
includes the central simples of every fusion subcategory. The trace of
the subcategory projector is imposed separately on every one of its orbits.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C

attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "J" => SimpleClass (Center C)
local notation "N" => fusionMultiplicity ℂ
local notation "F" => restrictionCoeff ℂ (Center.forget C)
variable {R : Type} [CommRing R] [Finite R]

/-- The constraints use the fusion rules, the universal grading and
the matrix of the forgetful functor. There is no pivot in this test. -/
structure FiniteCharacter (w : I → R) : Prop where
  unit : w (fusionUnitClass ℂ) = 1
  dual : ∀ i, w (fusionDualClass ℂ i) = w i
  mul : ∀ a i, w a * w i = ∑ j, (N a.rep i.rep j.rep : R) * w j
  global : ∑ i, w i ^ 2 ≠ 0
  socle : ∀ r : R, r ≠ 0 → r ∣ ∑ i, w i ^ 2
  orbits : ∀ n x, (Nat.card (fusionUniversalGradingGroup ℂ C) : R) *
    (∑ i ∈ univ.filter (· ∈ piece C (n+1) x), w i ^ 2) ≠ 0
  subcategories : ∀ S : ClosedSimpleClasses ℂ C, (∑ i ∈ univ.filter S.mem, w i ^ 2) ≠ 0
  orbitTrace : ∀ (S : ClosedSimpleClasses ℂ C) (x : I),
    ∑ i ∈ univ.filter (· ∈ orbit (B) S.mem x),
      ∑ a ∈ univ.filter S.mem, (N a.rep i.rep i.rep : R) * w a =
        ∑ a ∈ univ.filter S.mem, w a ^ 2
  center : ∀ b : J, (∑ i, (F i b : R) * w i) ≠ 0
  localCenter : ∀ (S : ClosedSimpleClasses ℂ C) (b : SimpleClass (Center S.Category))
    (m : ℕ), IndexFactor S m → (m : R) * (∑ i, (localRow S b i : R) * w i) ≠ 0

def FiniteObstruction (x : I) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (w : I → A), FiniteCharacter w ∧ w x = 0

namespace Residue
open scoped NumberField
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "K" => field (δ)
local notation "u" => lift (δ) (fun i => pivotalDimension_isIntegral ℂ p (SimpleClass.rep i))

include hs
omit [Finite R] in
theorem reduced_character (v : 𝓞 (K) →+* R)
    (hd : v (∑ i : I, u i ^ 2) ≠ 0)
    (soc : ∀ r : R, r ≠ 0 → r ∣ v (∑ i : I, u i ^ 2)) :
    FiniteCharacter (fun i => v (u i)) := by
  let D := ∑ i : I, u i ^ 2
  let s := simpleDoubleDualIso (C := C) ℂ
  have dim : emb (K) D = categoricalDimOfIso ℂ s := by
    simp only [D,map_sum,map_pow,lift_val,intrinsic_eq_spherical s p hs]
  have mass_eq (S : Finset I) :
      emb (K) (∑ i ∈ S, u i ^ 2) = ∑ i ∈ S, d i ^ 2 := by
    simp only [map_sum,map_pow,lift_val,pivotal_square p hs]
  have keep (t : 𝓞 (K)) (nz : emb (K) t ≠ 0)
      (hi : IsIntegral ℤ (categoricalDimOfIso ℂ s / emb (K) t)) : v t ≠ 0 :=
    survives _ _ hd nz (by rwa [show emb (K) (∑ i : I, u i ^ 2) = _ from dim])
  constructor
  · rw [← map_one v]
    apply congrArg v
    apply injective (K)
    rw [lift_val,map_one]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  · intro i
    apply congrArg v
    apply injective (K)
    rw [lift_val,lift_val]
    exact (pivotalDimension_dual_conj p i).trans (sphericalDimension_real p hs i.rep)
  · intro a i
    have eq : u a * u i = ∑ j : I, (N a.rep i.rep j.rep : 𝓞 (K)) * u j := by
      apply injective (K)
      simp only [map_mul,map_sum,map_natCast,lift_val]
      exact (pivotalDimension_tensor ℂ p a.rep i.rep).symm.trans (pivotalDimension_sum_simples ℂ p _)
    simpa only [map_mul,map_sum,map_natCast] using congrArg v eq
  · simpa only [map_sum,map_pow] using hd
  · simpa only [map_sum,map_pow] using soc
  · intro n x
    obtain ⟨k,hk⟩ := graded_mass s x n
    let m := Nat.card (fusionUniversalGradingGroup ℂ C)
    let S := univ.filter (· ∈ piece C (n+1) x)
    have eq : D = k * ((m : 𝓞 (K)) * ∑ i ∈ S, u i ^ 2) := by
      apply injective (K)
      rw [dim,hk,map_mul,map_mul,map_natCast,map_natCast,mass_eq,mul_left_comm]
      rfl
    change v D ≠ 0 at hd
    rw [eq,map_mul,map_mul,map_natCast,map_natCast,map_sum] at hd
    simp only [map_pow] at hd
    exact right_ne_zero_of_mul hd
  · intro S
    let := SimpleClass.fintype ℂ S.Category
    have eq : emb (K) (∑ i ∈ univ.filter S.mem, u i ^ 2) = S.categoricalDim := by
      rw [mass_eq,S.categoricalDim_eq_sum s]
      simp_rw [norm_eq C s]
      exact sum_subtype _ (by simp : ∀ i, i ∈ univ.filter S.mem ↔ S.mem i) (fun i => d i ^ 2)
    have nz : S.categoricalDim ≠ 0 := by
      rw [S.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
      exact categoricalDimOfIso_ne_zero ℂ _
    simpa only [map_sum,map_pow] using keep (∑ i ∈ univ.filter S.mem, u i ^ 2)
      (eq.trans_ne nz) (by rw [eq]; exact S.globalIndex_isIntegral s)
  · intro S x
    have eq : ∑ i ∈ univ.filter (· ∈ orbit (B) S.mem x),
        ∑ a ∈ univ.filter S.mem, (N a.rep i.rep i.rep : 𝓞 (K)) * u a =
          ∑ a ∈ univ.filter S.mem, u a ^ 2 := by
      apply injective (K)
      simp only [map_sum,map_mul,map_natCast,lift_val,map_pow]
      exact OrbitProjector.orbit_trace p S hs x
    simpa only [map_sum,map_mul,map_natCast,map_pow] using congrArg v eq
  · intro b
    let t := ∑ i : I, (F i b : 𝓞 (K)) * u i
    have eq : emb (K) t = pivotalDimension ℂ p b.rep.1 := by
      simp only [t,map_sum,map_mul,map_natCast,lift_val]
      exact (pivotalDimension_sum_simples ℂ p _).symm
    have nz : pivotalDimension ℂ p b.rep.1 ≠ 0 := by
      let := fusionCategory_center ℂ C
      rw [← centerDimension_eq_pivotalDimension p (ribbonCenterOfSpherical ℂ p hs)
        (centerBraidingTwist_induced p)]
      exact ribbonDimension_ne_zero _ b
    simpa only [t,map_sum,map_mul,map_natCast] using keep t (eq.trans_ne nz)
      (by rw [eq,intrinsic_eq_spherical s p hs]; exact sphericalClass_divisibility ℂ p hs b.rep)
  · intro S b m factor
    have ⟨nz,hi⟩ := local_class S p hs s factor b
    let t := (m : 𝓞 (K)) * ∑ i : I, (localRow S b i : 𝓞 (K)) * u i
    have eq : emb (K) t = (m : ℂ) * ∑ i : I, (localRow S b i : ℂ) * pivotalDimension ℂ p i.rep := by
      simp only [t,map_sum,map_mul,map_natCast,lift_val]
    simpa only [t,map_mul,map_sum,map_natCast] using keep t (eq.trans_ne nz) (by rw [eq]; exact hi)

theorem of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    FiniteObstruction x := by
  rw [intrinsic_eq_spherical s p hs,squaredNorm_eq_pivotal_sq p hs,← div_pow] at fail
  obtain ⟨A,c,f,v,_,hx,hd,soc⟩ := reduce (δ) (fun i => pivotalDimension_isIntegral ℂ p i.rep) x
    (simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)) (fun h => fail (h.pow 2))
  exact ⟨A,c,f,_,reduced_character p hs v hd soc,hx⟩

end Residue
end CatLib.Frobenius.Tower
