/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:23:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeSurvivors
public import CatLib.FusionCategory.Frobenius.OrbitEdgeTrace

/-! # Projecting integral relations on an orbit at the obstruction prime -/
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
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

local notation "k" => orbitIndex (B)

theorem relation_pair (place : AtPlace s b l P) {z : ℂ}
    (iz : IsIntegral ℤ z) (kill : IsIntegral ℤ (z/b))
    (mem : z*d y ∈ K n) (σ : A)
    (eq : contraction P (K n) = P.comap (conjugateEmbedding (K n) σ)) :
    Vanishes P (σ (z*d y/D s)) := by
  by_cases zero : z = 0
  · simpa [zero] using Vanishes.zero place.1.isPrime
  let E := K n
  let : NumberField E := { to_finiteDimensional := finite_stage C n }
  have dm : D s ∈ E := by
    rw [index_weight s y n]
    exact E.mul_mem (E.natCast_mem _) (mass_mem n y)
  have idim : IsIntegral ℤ (D s) := by
    rw [intrinsicDimension_eq_sum C s]
    exact IsIntegral.sum _ fun j _ => (dim_integral C j).pow 2
  let W : 𝓞 E := ⟨⟨_,dm⟩,(isIntegral_algebraMap_iff («B» := ℂ)).mp idim⟩
  let q : 𝓞 E := ⟨⟨_,mem⟩,(isIntegral_algebraMap_iff («B» := ℂ)).mp
    (iz.mul (dim_integral C y))⟩
  have ew : emb E W = D s := rfl
  have ez : emb E q = z * d y := rfl
  have dn := categoricalDimOfIso_ne_zero ℂ s
  have wn : W ≠ 0 := fun e => dn (by rw [← ew,e,map_zero])
  have dy := (signed_weights C).nonzero y
  have zn : emb E q ≠ 0 := mul_ne_zero zero dy
  have cond (t : 𝓞 E) (dv : q ∣ t * W) : t ∈ contraction P E := by
    rw [divides_iff E _ _ zn,map_mul,ew,ez] at dv
    apply place.2.2
    have r := (dv.mul (dim_integral C y)).mul kill
    convert r using 1
    field_simp
  have pm := place.1
  have pp : (contraction P E).IsPrime := Ideal.comap_isPrime (algebraicEmbedding E) P
  obtain ⟨u,un,v,vm,e⟩ := local_fraction pp.ne_top wn cond
  let f := conjugateEmbedding E σ
  rw [eq] at un vm
  refine ⟨f u,un,f v,vm,?_⟩
  change σ (emb E u) * _ = σ (emb E v)
  rw [← map_mul,← ez,← ew,← mul_div_assoc,← map_mul,e,map_mul,mul_div_cancel_left₀ _
    (show emb E W ≠ 0 by rw [ew]; exact dn)]

/-- Keep the orbit index in the denominator throughout the projection. -/
theorem relation_trace (place : AtPlace s b l P) (le : H ≤ K n)
    (stay : ¬ MovesOver (K n) H P) {z : ℂ}
    (iz : IsIntegral ℤ z) (kill : IsIntegral ℤ (z/b))
    (mem : ∀ y ∈ piece C n x, z*d y ∈ K n) :
    ∃ r : I → ℂ, (∀ y ∈ piece C n x, r y ∈ H ∧ Vanishes P (r y)) ∧
      (∑ y ∈ O n x, r y * d y) = z/(k x n : ℂ) := by
  apply project_scalar place.1.isPrime le
  · intro y hy
    rw [div_mul_eq_mul_div]
    exact (K n).div_mem (mem y hy) ((K n).natCast_mem _)
  intro y hy σ fix
  have e : z/(k x n : ℂ)*d y / weight C n x = z*d y/D s := by
    rw [index_weight s x n,div_mul_eq_mul_div,div_div]
  rw [e]
  exact relation_pair place iz kill (mem y hy) σ (by_contra fun ne => stay ⟨σ,fix,ne⟩)


/-- Each pivot is congruent to a killed relation, up to a retained
space and terms with coefficients in the maximal ideal. All the pivots
can be removed at once, including when they interact. -/
theorem relation_elimination (place : AtPlace s b l P) (le : H ≤ K n)
    (stay : ¬ MovesOver (K n) H P)
    (L : Submodule ℚ ℂ) (stable : ∀ t ∈ H, ∀ z ∈ L, t*z ∈ L)
    (rows : ∀ i ∈ piece C n x, d i ∈ L ∨
      ∃ (z : ℂ) (c : I → ℂ), IsIntegral ℤ z ∧ IsIntegral ℤ (z/b) ∧
        (∀ j ∈ piece C n x, z*d j ∈ K n ∧ c j ∈ H ∧ Vanishes P (c j)) ∧
        d i - (z/(k x n : ℂ) + ∑ j ∈ O n x, c j * d j) ∈ L) :
    orbitSpan n x ≤ L := by
  have all : ∀ i ∈ O n x, d i ∈ L := by
    apply local_elimination place.1.isPrime L stable
    intro i hi
    rcases rows i (mem_filter.mp hi).2 with hit | ⟨z,c,iz,kill,hc,eq⟩
    · refine ⟨fun _ => 0,fun _ _ => ⟨H.zero_mem,Vanishes.zero place.1.isPrime⟩,?_⟩
      simpa using hit
    obtain ⟨r,hr,e⟩ := relation_trace place le stay iz kill (x := x)
      (fun j hj => (hc j hj).1)
    refine ⟨fun j => r j + c j,fun j hj => ?_,?_⟩
    · have hj' := (mem_filter.mp hj).2
      exact ⟨H.add_mem (hr j hj').1 (hc j hj').2.1,
        (hr j hj').2.add place.1.isPrime (hc j hj').2.2⟩
    simp only [add_mul,sum_add_distrib,e]
    exact eq
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact all _ i.property

end CatLib.Frobenius.Tower.OrbitDegree
