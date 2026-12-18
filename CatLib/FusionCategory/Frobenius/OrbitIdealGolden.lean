/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:24:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitIdealTest
public import CatLib.FusionCategory.Frobenius.UnitFibonacci

/-! # A fourth-power obstruction at primes inert in the Fibonacci field -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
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
open DeligneExchange
local notation "Zbar" => integralClosure ℤ ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

def NoGoldenRoot (l : ℕ) : Prop := ∀ z : ZMod l, z ^ 2 ≠ 1 + z

theorem golden_card {R : Type*} [CommRing R] [Nontrivial R] (pr : l.Prime)
    (inert : NoGoldenRoot l) (van : (l : R) = 0) {a : R} (eq : a ^ 2 = 1 + a) :
    l ^ 2 ∣ Nat.card R := by
  let : Fact l.Prime := ⟨pr⟩
  let : CharP R l := (CharP.charP_iff_prime_eq_zero pr).mpr van
  let f := ZMod.castHom (dvd_refl l) R
  let g : ZMod l × ZMod l →+ R :=
    { toFun := fun w => f w.1 + f w.2 * a
      map_zero' := by simp
      map_add' := by intro u v; simp only [Prod.fst_add,Prod.snd_add,map_add,add_mul]; ring }
  have inj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    rintro ⟨u,v⟩ e
    change f u + f v * a = 0 at e
    by_cases zero : v = 0
    · rw [zero,map_zero,zero_mul,add_zero] at e
      exact Prod.ext (f.injective (e.trans (map_zero f).symm)) zero
    exfalso
    have t : f (-u / v) = a := by
      apply ((isUnit_iff_ne_zero.mpr zero).map f).mul_right_cancel
      rw [← map_mul,div_mul_cancel₀ _ zero,map_neg]
      linear_combination -e
    apply inert (-u / v)
    apply f.injective
    rw [map_pow,map_add,map_one,t,eq]
  have dv := AddSubgroup.card_dvd_of_injective g inj
  simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card,sq] using dv

theorem golden_norm {P : Ideal (Zbar)} (pm : P.IsMaximal) (pr : l.Prime)
    (mem : (l : Zbar) ∈ P) (inert : NoGoldenRoot l)
    (E : IntermediateField ℚ ℂ) [NumberField E] {z : 𝓞 E} (eq : z ^ 2 = 1 + z) :
    l ^ 2 ∣ Ideal.absNorm (contraction P E) := by
  let Q := contraction P E
  let : Q.IsPrime := Ideal.comap_isPrime (algebraicEmbedding E) P
  have van : (l : 𝓞 E) ∈ Q := by
    change algebraicEmbedding E (l : 𝓞 E) ∈ P
    rwa [map_natCast]
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  apply golden_card pr inert (a := Ideal.Quotient.mk Q z)
  · rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr van
  · rw [← map_pow,eq,map_add,map_one]

theorem stage_golden (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (n : ℕ) : ∃ z : 𝓞 (K n), z ^ 2 = 1 + z := by
  let z := stageScalar (loop.stage n)
  have eq : emb (K n) z = d a := rfl
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs a) with e|e
  · refine ⟨z,injective (K n) ?_⟩
    rw [map_pow,map_add,map_one,eq]
    simpa only [e] using fib_equation p loop
  · refine ⟨-z,injective (K n) ?_⟩
    rw [map_pow,map_add,map_one,map_neg,eq]
    simpa only [e,neg_neg] using fib_equation p loop

theorem noGoldenRoot_two : NoGoldenRoot 2 := by
  unfold NoGoldenRoot
  decide

theorem noGoldenRoot_three : NoGoldenRoot 3 := by
  unfold NoGoldenRoot
  decide

def GoldenTest (V : Set I) (l : ℕ) : Prop :=
  NoGoldenRoot l → ∀ n (t : 𝓞 (K n)), t ∈ blockIdeal n V →
    l ^ 4 ∣ (Algebra.norm ℤ t).natAbs

theorem golden_test (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (test : ScalarTest s V l b) (pr : l.Prime) :
    GoldenTest V l := by
  intro inert n t ht
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  obtain ⟨P,pm,mem,block⟩ := block_test test pr
  obtain ⟨z,eq⟩ := stage_golden p hs loop n
  have dv := golden_norm pm pr mem inert (K n) eq
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  exact (pow_dvd_pow_of_dvd dv 2).trans
    (ideal_square_norm (Ideal.dvd_span_singleton.mpr (block.square n ht)))

theorem failure_golden (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (fail : ¬ IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ∃ l : ℕ, l.Prime ∧ ∀ n, l ^ 2 ∣ blockSize n x ∧
      (NoGoldenRoot l → l ^ 4 ∣ blockSize n x) := by
  obtain ⟨V,l,sub,_,pr,_,⟨P,pm,mem,block⟩,_⟩ := failure_ideals s fail
  refine ⟨l,pr,fun n => ?_⟩
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have dv := Ideal.absNorm_dvd_absNorm_of_le ((block_subset sub n).trans (block.square n))
  rw [map_pow] at dv
  refine ⟨(pow_dvd_pow_of_dvd (prime_norm pm pr mem (K n)) 2).trans dv,fun inert => ?_⟩
  obtain ⟨z,eq⟩ := stage_golden p hs loop n
  rw [show 4 = 2 * 2 from rfl,pow_mul]
  exact (pow_dvd_pow_of_dvd (golden_norm pm pr mem inert (K n) eq) 2).trans dv

theorem of_golden_block (p : PivotalStructure C) (hs : p.IsSpherical)
    (loop : FibonacciLoop a) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (exclude : ∀ l : ℕ, l.Prime → ∃ n, ¬ l ^ 2 ∣ blockSize n x ∨
      NoGoldenRoot l ∧ ¬ l ^ 4 ∣ blockSize n x) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨l,pr,all⟩ := failure_golden p hs loop s fail
  obtain ⟨n,miss|⟨inert,miss⟩⟩ := exclude l pr
  · exact miss (all n).1
  · exact miss ((all n).2 inert)

end CatLib.Frobenius.Tower.OrbitDegree
