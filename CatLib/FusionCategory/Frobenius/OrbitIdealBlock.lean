/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:20:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitIdealPlace

/-! # Joint congruences on signed multiplicities in each orbit

A single ambient prime detects every missing row. On the whole
missing-by-missing block of a normalized orbit projector, the
congruence holds modulo the square of the contracted prime.
-/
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

theorem Clears.factor {L U F : Ideal (𝓞 (K n))} (cx : Clears n x L) (cy : Clears n y U)
    (hy : y ∈ piece C n x) (eq : Ideal.span {scaledNorm n x} = L ^ 2 * F) :
    Ideal.span {scaledProduct hy} = L * U * F := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have ne : L ≠ 0 := by
    intro z
    rw [z,sq,zero_mul,zero_mul,Ideal.zero_eq_bot] at eq
    have e := Ideal.span_singleton_eq_bot.mp eq
    exact scaled_norm_ne n x (by rw [e,map_zero])
  apply mul_left_cancel₀ ne
  rw [cx.transport cy hy,eq,sq]
  ac_rfl

theorem Clears.product_mem {L U : Ideal (𝓞 (K n))} (cx : Clears n x L) (cy : Clears n y U)
    (hy : y ∈ piece C n x) : scaledProduct hy ∈ L * U := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  obtain ⟨J,⟨F,hf⟩,cj⟩ := denominator_ideal n x
  have eq : J = L := by ext t; rw [cj t,cx t]
  apply Ideal.dvd_span_singleton.mp
  exact ⟨F,cx.factor cy hy (eq ▸ hf)⟩

def stageScalar (ha : a ∈ T n) : 𝓞 (K n) :=
  ⟨⟨_,(field_mem (closed_stage (B) n)).mpr (member ha)⟩,
    (isIntegral_algebraMap_iff («B» := ℂ)).mp (dim_integral C a)⟩

def coefficientSum (n : ℕ) (x y : I) : 𝓞 (K n) :=
  ∑ a : ↥(univ.filter (· ∈ T n)), (M a.val x y : 𝓞 (K n)) *
    stageScalar (mem_filter.mp a.property).2

theorem coefficientSum_eq (hy : y ∈ piece C n x) :
    coefficientSum n x y = scaledProduct hy := by
  apply injective (K n)
  rw [scaled_val,orbit_product hy,mul_div_cancel_left₀ _ (relative_ne n x),
    ← sum_attach,attach_eq_univ,coefficientSum,map_sum]
  apply sum_congr rfl
  intro a _
  rw [map_mul,map_intCast]
  rfl

variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

def BlockTest (V : Set I) (P : Ideal (Zbar)) : Prop :=
  ∀ n x, x ∉ V →
    (∀ L, Clears n x L → LocalDefect n x (contraction P (K n)) L) ∧
    ∀ y ∈ piece C n x, coefficientSum n x y ∈ contraction P (K n) ∧
      (y ∉ V → coefficientSum n x y ∈ contraction P (K n) ^ 2)

theorem block_test (test : ScalarTest s V l b) (pr : l.Prime) :
    ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧ BlockTest V P := by
  obtain ⟨P,pm,mem,all⟩ := joint_defect test pr
  refine ⟨P,pm,mem,fun n x out => ⟨all n x out,?_⟩⟩
  intro y hy
  obtain ⟨L,_,cx⟩ := denominator_ideal n x
  obtain ⟨U,_,cy⟩ := denominator_ideal n y
  have prod := cx.product_mem cy hy
  have le := (all n x out L cx).1
  rw [coefficientSum_eq hy]
  refine ⟨le (Ideal.mul_le_left prod),fun miss => ?_⟩
  rw [sq]
  exact (mul_le_mul' le (all n y miss U cy).1 : L * U ≤ _) prod

/-- All signed coefficient sums on pairs of missing labels, allowing
different orbits of the same stage. -/
def blockIdeal (n : ℕ) (V : Set I) : Ideal (𝓞 (K n)) :=
  Ideal.span {t | ∃ x ∉ V, ∃ y ∉ V, y ∈ piece C n x ∧ t = coefficientSum n x y}

theorem BlockTest.square {P : Ideal (Zbar)} (test : BlockTest V P) (n : ℕ) :
    blockIdeal n V ≤ contraction P (K n) ^ 2 := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x,hx,y,hy,mem,rfl⟩
  exact ((test n x hx).2 y mem).2 hy

theorem prime_norm {P : Ideal (Zbar)} (pm : P.IsMaximal) (pr : l.Prime)
    (mem : (l : Zbar) ∈ P) (E : IntermediateField ℚ ℂ) [NumberField E] :
    l ∣ Ideal.absNorm (contraction P E) := by
  let m := Ideal.absNorm (contraction P E)
  have hm : (m : Zbar) ∈ P := by
    have h' : algebraicEmbedding E (m : 𝓞 E) ∈ P := Ideal.absNorm_mem (contraction P E)
    rwa [map_natCast] at h'
  by_contra no
  have dv : ¬ (l : ℤ) ∣ (m : ℤ) := by exact_mod_cast no
  obtain ⟨a,b',e⟩ := (Nat.prime_iff_prime_int.mp pr).coprime_iff_not_dvd.mpr dv
  have one : (1 : Zbar) ∈ P := by
    have eq : (a : Zbar)*l + (b' : Zbar)*m = 1 := by exact_mod_cast e
    rw [← eq]
    exact P.add_mem (P.mul_mem_left _ mem) (P.mul_mem_left _ hm)
  exact pm.ne_top (P.eq_top_of_isUnit_mem one isUnit_one)

theorem block_norm (test : ScalarTest s V l b) (pr : l.Prime)
    (n : ℕ) (a : 𝓞 (K n)) (ha : a ∈ blockIdeal n V) :
    l ^ 2 ∣ (Algebra.norm ℤ a).natAbs := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  obtain ⟨P,pm,mem,block⟩ := block_test test pr
  exact (pow_dvd_pow_of_dvd (prime_norm pm pr mem (K n)) 2).trans
    (ideal_square_norm (Ideal.dvd_span_singleton.mpr (block.square n ha)))

end CatLib.Frobenius.Tower.OrbitDegree
