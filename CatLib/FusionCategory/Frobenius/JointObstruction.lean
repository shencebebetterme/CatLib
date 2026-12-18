/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:59:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CommonSupport
public import CatLib.FusionCategory.Frobenius.OrbitCompression

/-! # Joint finite and categorical obstruction

The support selected by the finite quotient works for all stages, for
every excluded label, and for both the ordinary and signed fusion tests.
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

namespace Residue
open scoped NumberField

variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
local notation "K" => field (δ)
local notation "u" => lift (δ) (fun i => pivotalDimension_isIntegral ℂ p (SimpleClass.rep i))

include hs in
omit [Finite R] in
theorem reduction_kernel (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (v : 𝓞 (K) →+* R) (hd : v (∑ i : I, u i ^ 2) ≠ 0) :
    ∃ Q, ReductionKernel s {i | v (u i) ≠ 0} Q := by
  let Q := (LinearMap.ker v.toIntAlgHom.toLinearMap).map (emb (K)).toIntAlgHom.toLinearMap
  have mem (z : ℂ) : z ∈ Q ↔ ∃ t : 𝓞 (K), v t = 0 ∧ emb (K) t = z := Iff.rfl
  have signed (i : I) : ∃ t : 𝓞 (K), emb (K) t = d i ∧ (v t = 0 ↔ v (u i) = 0) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs i) with e | e
    · exact ⟨u i,e,Iff.rfl⟩
    exact ⟨-u i,by rw [map_neg,lift_val,e,neg_neg],by rw [map_neg,neg_eq_zero]⟩
  refine ⟨Q,?_,?_,?_,?_⟩
  · intro i
    change v (u i) ≠ 0 ↔ d i ∉ Q
    obtain ⟨t,ht,vt⟩ := signed i
    rw [mem]
    apply not_congr
    refine ⟨fun h => ⟨t,vt.mpr h,ht⟩,?_⟩
    rintro ⟨a,ha,eq⟩
    exact vt.mp ((injective (K) (eq.trans ht.symm)) ▸ ha)
  · intro i z hz
    obtain ⟨a,ha0,rfl⟩ := (mem z).mp hz
    obtain ⟨t,ht,_⟩ := signed i
    exact (mem _).mpr ⟨t*a,by rw [map_mul,ha0,mul_zero],by rw [map_mul,ht]⟩
  · intro z hz nz div
    obtain ⟨a,ha0,rfl⟩ := (mem z).mp hz
    apply survives _ v hd nz _ ha0
    simpa only [map_sum,map_pow,lift_val,intrinsic_eq_spherical s p hs] using div
  · intro i hi j hj div
    have z : v (u i) = 0 := not_not.mp hi
    obtain ⟨a,ha,va⟩ := signed i
    obtain ⟨b,hb,vb⟩ := signed j
    have e : a ∣ b := by
      rw [divides_iff (K) _ _ (ha.trans_ne ((signed_weights C).nonzero i)),ha,hb]
      exact div
    obtain ⟨t,rfl⟩ := e
    exact hj (vb.mp (by rw [map_mul,va.mpr z,zero_mul]))

include hs in
theorem common_kernel (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (w : I → A) (Q : Submodule ℤ ℂ),
      FiniteCharacter w ∧ PrimeOrbit.Compression w ∧ w x = 0 ∧ ReductionKernel s {i | w i ≠ 0} Q := by
  rw [intrinsic_eq_spherical s p hs,squaredNorm_eq_pivotal_sq p hs,← div_pow] at fail
  obtain ⟨A,c,f,v,onto,hx,hd,soc⟩ := reduce (δ) (fun i => pivotalDimension_isIntegral ℂ p i.rep) x
    (simple_quantumDimension_ne_zero ℂ (X := x.rep) (p.iso.app x.rep)) (fun h => fail (h.pow 2))
  obtain ⟨Q,hQ⟩ := reduction_kernel p hs s v hd
  exact ⟨A,c,f,_,Q,reduced_character p hs v hd soc,compression p hs v onto hd soc,hx,hQ⟩

end Residue

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)

/-- The support and prime are fixed throughout. All conditions are stated
without assuming divisibility or failure of any simple quotient. -/
structure JointObstruction (V : Set I) (l : ℕ) : Prop where
  reduced : ∃ (A : Type) (_ : CommRing A) (_ : Finite A) (w : I → A),
    FiniteCharacter w ∧ PrimeOrbit.Compression w ∧ V = {i | w i ≠ 0}
  prime : PrimeOrbit.Test V l
  signed : ∀ x ∉ V, ∀ n, ObstructionSet C n x V
  center : CenterObstruction p hs V
  different : ∀ x ∉ V, ∀ y ∈ V, d y ^ 2 ≠ d x ^ 2
  pairs : ∀ x ∉ V, ∀ n, PairObstruction n x
  even : Nat.card (fusionUniversalGradingGroup ℂ C) = 2 → ∀ x ∉ V, EvenPairObstruction x

include hs in
theorem joint_failures (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l ∧
      ∀ i ∉ V, ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s i)) := by
  obtain ⟨A,c,f,w,Q,hw,compress,hx,k⟩ := Residue.common_kernel p hs s x fail
  obtain ⟨l,t⟩ := PrimeOrbit.common_prime hw
  refine ⟨{i | w i ≠ 0},l,fun h => h hx,⟨⟨A,c,f,w,hw,compress,rfl⟩,t,fun i hi n =>
    k.obstruction n hi,k.center p hs,?_,fun i hi n => pair_obstruction_of_failure s n i (k.miss hi),
    fun two i hi => even_pair_obstruction s two i (k.miss hi)⟩,fun _ hi => k.miss hi⟩
  intro i hi j hj
  simpa only [norm_eq C s] using bad_ne_norm s i (k.separates i hi hj)


include hs in
theorem joint_of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, x ∉ V ∧ JointObstruction p hs V l := by
  obtain ⟨V,l,out,h,_⟩ := joint_failures p hs s x fail
  exact ⟨V,l,out,h⟩

/-- For a two-label orbit one and the same prime divides every crossing
multiplicity. At the prime two the grading factor forces divisibility by four. -/
theorem JointObstruction.pair {V : Set I} {l : ℕ} (h : JointObstruction p hs V l)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {n : ℕ} {x y : I} (hx : x ∉ V) (pair : piece C (n+1) x = {x,y})
    (a : I) (ha : a ∈ (B).upperCentralSeries (n+1)) (occ : (B).Occurs a x y) :
    (if l = 2 then 4 else l) ∣ N a.rep x.rep y.rep ∧ 3 ≤ N a.rep x.rep y.rep :=
  ⟨h.prime.pair_multiple pair hx a ha two,h.prime.pair_lower pair hx a ha two occ⟩

end CatLib.Frobenius.Tower

namespace CatLib.Frobenius
open CategoryTheory FusionCenter Tower
open scoped Classical
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- An unsigned criterion with no pivotal data in the integer test. -/
theorem divisibility_of_prime_support (p : PivotalStructure C) (hs : p.IsSpherical)
    (full : ∀ V l, PrimeOrbit.Test (C := C) V l → V = Set.univ) :
    Divisibility C := by
  intro s X _ u
  let x := SimpleClass.of X
  rw [← squaredNormOfIso_congr ℂ (SimpleClass.repOfIso X) (s x) u]
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨l,h⟩ := PrimeOrbit.common_prime hw
  exact (show x ∈ {i | w i ≠ 0} from (full _ _ h).symm ▸ Set.mem_univ x) hx

end CatLib.Frobenius
