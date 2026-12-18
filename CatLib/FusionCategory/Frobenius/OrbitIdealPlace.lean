/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:19:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitIdealPrime

/-! # One prime of the algebraic integers for all stages and all missing labels -/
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
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

def algebraicEmbedding (E : IntermediateField ℚ ℂ) : 𝓞 E →+* (Zbar) :=
  (emb E).codRestrict (Zbar) fun t =>
    (NumberField.RingOfIntegers.isIntegral t).map (emb E).toIntAlgHom

def contraction (P : Ideal (Zbar)) (E : IntermediateField ℚ ℂ) :=
  P.comap (algebraicEmbedding E)

theorem common_prime (test : ScalarTest s V l b) (pr : l.Prime) :
    ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧
      ∀ (E : IntermediateField ℚ ℂ) (t : 𝓞 E),
        IsIntegral ℤ (emb E t * D s / b) → t ∈ contraction P E := by
  let J : Ideal (Zbar) :=
    { carrier := {t | IsIntegral ℤ ((t : ℂ) * D s / b)}
      zero_mem' := by simp [isIntegral_zero]
      add_mem' := by
        intro i j hi hj
        simp only [Set.mem_ofPred_eq,Subalgebra.coe_add,add_mul,add_div] at *
        exact hi.add hj
      smul_mem' := by
        intro r i hi
        change IsIntegral ℤ (((r * i : Zbar) : ℂ) * D s / b)
        rw [Subalgebra.coe_mul,mul_assoc,mul_div_assoc]
        exact (show IsIntegral ℤ (r : ℂ) from r.property).mul hi }
  have proper : J ≠ ⊤ := by
    intro eq
    have h1 : (1 : Zbar) ∈ J := eq.symm ▸ Submodule.mem_top
    apply (Nat.prime_iff_prime_int.mp pr).not_dvd_one
    apply (test.global 1).mp
    change IsIntegral ℤ (((1 : Zbar) : ℂ) * D s / b) at h1
    simpa using h1
  obtain ⟨P,pm,le⟩ := Ideal.exists_le_maximal J proper
  refine ⟨P,pm,le ?_,fun E t ht => le (show algebraicEmbedding E t ∈ J from ht)⟩
  change IsIntegral ℤ (((l : Zbar) : ℂ) * D s / b)
  simpa using (test.global (l : ℤ)).mpr dvd_rfl

theorem Clears.whole {L : Ideal (𝓞 (K n))} (clear : Clears n x L)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {t : 𝓞 (K n)} (mem : t ∈ L) :
    IsIntegral ℤ (emb (K n) t * D s / d x) := by
  rw [index_weight s x n,mul_left_comm,mul_div_assoc]
  apply (isIntegral_natCast _).mul
  rw [weight,mass,mul_sum,sum_div]
  apply IsIntegral.sum
  intro y hy
  convert ((clear t).mp mem y (mem_filter.mp hy).2).mul (dim_integral C y) using 1
  ring

theorem Clears.local_square {L : Ideal (𝓞 (K n))} (clear : Clears n x L)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {t : 𝓞 (K n)} (mem : t * indexDimension n x ∈ L ^ 2) :
    IsIntegral ℤ (emb (K n) t * D s / d x) := by
  have q : IsIntegral ℤ (emb (K n) t * ((k x n : ℂ) * D s) * (weight C n x / d x ^ 2)) := by
    rw [weight,mass,sum_div,mul_sum]
    apply IsIntegral.sum
    intro i hi
    rw [← div_pow,← indexDimension_val n x s,← map_mul]
    exact clear.square mem (mem_filter.mp hi).2
  apply IsIntegral.of_pow (by decide : 0 < 2)
  have it := (NumberField.RingOfIntegers.isIntegral t).map (emb (K n)).toIntAlgHom
  convert it.mul q using 1
  change _ = emb (K n) t * _
  rw [index_weight s x n]
  ring

theorem Clears.local_index {L : Ideal (𝓞 (K n))} (clear : Clears n x L)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    {t : 𝓞 (K n)} (mem : t * (k x n : 𝓞 (K n)) ∈ L) :
    IsIntegral ℤ (emb (K n) t * D s / d x) := by
  rw [index_weight s x n,← mul_assoc,← map_natCast (emb (K n)),← map_mul,
    weight,mass,mul_sum,sum_div]
  apply IsIntegral.sum
  intro y hy
  convert ((clear _).mp mem y (mem_filter.mp hy).2).mul (dim_integral C y) using 1
  ring

def LocalDefect (n : ℕ) (x : I) (Q L : Ideal (𝓞 (K n))) : Prop :=
  L ≤ Q ∧ ∀ t : 𝓞 (K n),
    t * (k x n : 𝓞 (K n)) ∈ L ∨ t * indexDimension n x ∈ L ^ 2 → t ∈ Q

theorem joint_defect (test : ScalarTest s V l b) (pr : l.Prime) :
    ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧
      ∀ n x, x ∉ V → ∀ L, Clears n x L → LocalDefect n x (contraction P (K n)) L := by
  obtain ⟨P,pm,mem,le⟩ := common_prime test pr
  refine ⟨P,pm,mem,fun n x out L clear => ?_⟩
  have force (t : 𝓞 (K n)) (ok : IsIntegral ℤ (emb (K n) t * D s / d x)) :
      t ∈ contraction P (K n) := by
    apply le
    have ans := ok.mul ((test.support x).mp out)
    rwa [div_mul_div_cancel₀ ((signed_weights C).nonzero x)] at ans
  exact ⟨fun _ ht => force _ (clear.whole s ht),fun _ ht =>
    force _ (ht.elim (fun e => clear.local_index s e) (fun e => clear.local_square s e))⟩

theorem common_square (test : ScalarTest s V l b) (pr : l.Prime) :
    ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧
      ∀ n x, x ∉ V → scaledNorm n x ∈ (contraction P (K n)) ^ 2 := by
  obtain ⟨P,pm,mem,all⟩ := joint_defect test pr
  refine ⟨P,pm,mem,fun n x out => ?_⟩
  obtain ⟨L,dv,clear⟩ := denominator_ideal n x
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have inc := (all n x out L clear).1
  have sub : L ^ 2 ≤ (contraction P (K n)) ^ 2 := by
    rw [sq,sq]
    exact mul_le_mul' inc inc
  exact sub (Ideal.dvd_span_singleton.mp dv)

theorem Family.excess {c : ℕ} {m : I → ℕ} (fac : Family n x c m)
    (test : ScalarTest s V l b) (pr : l.Prime) (hy : y ∈ piece C n x) (out : y ∉ V) :
    l ∣ m y ∧ l ^ 2 ∣ normSize n y ∧
      ∀ r : ℕ, m y ^ 2 ∣ r * allowance n y → l ∣ r := by
  obtain ⟨e,clear⟩ := fac y hy
  have all := allowance_prime test out clear
  have dv := pr.dvd_of_dvd_pow (all (m y ^ 2) (dvd_mul_right _ _))
  exact ⟨dv,e.symm ▸ dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd dv 2) c,all⟩

theorem prime_square_norm (test : ScalarTest s V l b) (pr : l.Prime)
    (out : x ∉ V) (n : ℕ) : l ^ 2 ∣ normSize n x := by
  obtain ⟨_,_,fac⟩ := norm_family n x
  exact (fac.excess test pr ((piece_eq_iff ..).mp rfl) out).2.1

end CatLib.Frobenius.Tower.OrbitDegree
