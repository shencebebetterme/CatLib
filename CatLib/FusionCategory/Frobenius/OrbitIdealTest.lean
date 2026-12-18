/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:22:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitIdealBlock

/-! # A simultaneous square obstruction without a pivotal structure -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
open scoped NumberField
local notation "hu" => And.right (fusionBasedRingData_isFusion (C := C) ℂ)
local notation "h" => relativeMass (B) (hu)
local notation "k" => orbitIndex (B)
local notation "D" => categoricalDimOfIso ℂ
local notation "Zbar" => integralClosure ℤ ℂ

theorem intrinsic_scalar (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l b, V ⊆ bad C x ∧ x ∉ V ∧ Nat.Prime l ∧ ScalarTest s V l b := by
  rw [norm_eq C s,← div_pow,intrinsicDimension_eq_sum C s] at fail
  let E := Residue.field d
  let := numberField d (dim_integral C)
  let u := lift d (dim_integral C)
  let W := ∑ i : I, u i ^ 2
  obtain ⟨R,_,_,v,onto,hx,hd,soc⟩ :=
    Residue.reduce d (dim_integral C) x ((signed_weights C).nonzero x) (fun ok => fail (ok.pow 2))
  obtain ⟨l,prime,van,units⟩ := residue_prime hd soc
  have nx : emb E (u x) ≠ 0 := (signed_weights C).nonzero x
  obtain ⟨b,nz,eq⟩ := scalar_kernel E v onto hx nx hd soc
  let V := {i : I | v (u i) ≠ 0}
  have supp (i : I) : i ∉ V ↔ IsIntegral ℤ (d i / b) := by
    simpa only [u,E,lift_val,V,Set.mem_ofPred_eq,not_ne_iff] using eq (u i)
  have sub : V ⊆ bad C x := by
    intro i hi div
    apply hi
    obtain ⟨t,e⟩ := (divides_iff E (u x) (u i) nx).mpr div
    rw [e,map_mul,show v (u x) = 0 from hx,zero_mul]
  refine ⟨V,l,b,sub,fun hh => hh hx,prime,nz,supp,fun m => ?_⟩
  have val : emb E W = D s := by
    simp only [W,u,E,map_sum,map_pow,lift_val,intrinsicDimension_eq_sum C s]
  rw [← val,← map_intCast (emb E) m,← map_mul,← eq,map_mul,map_intCast]
  constructor
  · exact fun e => by_contra fun no => hd ((units m no).mul_right_eq_zero.mp e)
  rintro ⟨t,rfl⟩
  rw [Int.cast_mul,Int.cast_natCast,mul_comm (l : R),mul_assoc,show (l : R) * v W = 0 from van,mul_zero]

variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

/-- The denominator and trace conditions are imposed at the same prime. -/
def IdealTest (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (V : Set I) (l : ℕ) : Prop :=
  SpanTest s V l ∧
  (∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧ BlockTest V P) ∧
  (∀ n (a : 𝓞 (K n)), a ∈ blockIdeal n V → l ^ 2 ∣ (Algebra.norm ℤ a).natAbs) ∧
  ∀ n x, ∃ c m, Family n x c m ∧ ∀ y ∈ piece C n x, y ∉ V →
    l ∣ m y ∧ l ^ 2 ∣ normSize n y ∧
      ∀ r : ℕ, m y ^ 2 ∣ r * allowance n y → l ∣ r

theorem ideal_test (test : ScalarTest s V l b) (pr : l.Prime) : IdealTest s V l := by
  refine ⟨span_test test pr,block_test test pr,block_norm test pr,fun n x => ?_⟩
  obtain ⟨c,m,fac⟩ := norm_family n x
  exact ⟨c,m,fac,fun _ => fac.excess test pr⟩

theorem failure_ideals (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ V l, V ⊆ bad C x ∧ x ∉ V ∧ Nat.Prime l ∧ IdealTest s V l := by
  obtain ⟨V,l,b,sub,out,pr,test⟩ := intrinsic_scalar s fail
  exact ⟨V,l,sub,out,pr,ideal_test test pr⟩

def blockSize (n : ℕ) (x : I) : ℕ :=
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  Ideal.absNorm (blockIdeal n (bad C x))

theorem block_subset (sub : V ⊆ bad C x) (n : ℕ) :
    blockIdeal n (bad C x) ≤ blockIdeal n V := by
  apply Ideal.span_mono
  rintro t ⟨i,hi,j,hj,mem,eq⟩
  exact ⟨i,fun e => hi (sub e),j,fun e => hj (sub e),mem,eq⟩

theorem blockSize_dvd (n : ℕ) (x : I) : blockSize n x ∣ normSize n x := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have mem : x ∈ piece C n x := (piece_eq_iff ..).mp rfl
  have out : x ∉ bad C x := fun no => no (by
    rw [div_self ((signed_weights C).nonzero x)]; exact isIntegral_one)
  have h' : scaledNorm n x ∈ blockIdeal n (bad C x) := Ideal.subset_span
    ⟨x,out,x,out,mem,(coefficientSum_eq mem).symm⟩
  rw [normSize,← Ideal.absNorm_span_singleton]
  exact Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr h')

theorem failure_blockSize (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ l : ℕ, l.Prime ∧ ∀ n, l ^ 2 ∣ blockSize n x := by
  obtain ⟨V,l,sub,_,pr,_,⟨P,pm,mem,block⟩,_⟩ := failure_ideals s fail
  refine ⟨l,pr,fun n => ?_⟩
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have dv := pow_dvd_pow_of_dvd (prime_norm pm pr mem (K n)) 2
  rw [← map_pow] at dv
  exact dv.trans (Ideal.absNorm_dvd_absNorm_of_le ((block_subset sub n).trans (block.square n)))

theorem of_squarefree_block_gcd (n j : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (sf : Squarefree (Nat.gcd (blockSize n x) (blockSize j x))) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨l,pr,dv⟩ := failure_blockSize s fail
  exact (Nat.prime_iff.mp pr).not_isUnit (sf l (by rw [← sq]; exact Nat.dvd_gcd (dv n) (dv j)))

end CatLib.Frobenius.Tower.OrbitDegree
