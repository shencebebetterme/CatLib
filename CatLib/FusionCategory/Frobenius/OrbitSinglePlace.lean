/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:30:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitLocalTrace

/-! # Two primes above the same rational prime on a visible missing row -/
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

def conjugateEmbedding (E : IntermediateField ℚ ℂ) (σ : A) : 𝓞 E →+* (Zbar) :=
  (σ.toRingEquiv.toRingHom.comp (emb E)).codRestrict (Zbar) fun t =>
    (NumberField.RingOfIntegers.isIntegral t).map
      (σ.toRingEquiv.toRingHom.comp (emb E)).toIntAlgHom

def SinglePlace (E : IntermediateField ℚ ℂ) (l : ℕ) : Prop :=
  ∀ P Q : Ideal (𝓞 E), P.IsPrime → Q.IsPrime → (l : 𝓞 E) ∈ P → (l : 𝓞 E) ∈ Q → P = Q

variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

theorem local_vanish_at (test : ScalarTest s V l b)
    {P : Ideal (Zbar)} (pm : P.IsMaximal)
    (force : ∀ (E : IntermediateField ℚ ℂ) (t : 𝓞 E),
      IsIntegral ℤ (emb E t * D s / b) → t ∈ contraction P E)
    (out : x ∉ V) (hy : y ∈ piece C n x) (σ : A)
    (eq : contraction P (K n) = P.comap (conjugateEmbedding (K n) σ)) :
    Vanishes P (σ (d x * d y / weight C n x)) := by
  let E := K n
  let : NumberField E := { to_finiteDimensional := finite_stage C n }
  let W : 𝓞 E := ⟨⟨_,mass_mem n x⟩,(isIntegral_algebraMap_iff («B» := ℂ)).mp
    (IsIntegral.sum _ fun j _ => (dim_integral C j).pow 2)⟩
  let z := (h x n : 𝓞 E) * scaledProduct hy
  have ew : emb E W = weight C n x := rfl
  have ez : emb E z = d x * d y := by
    rw [show z = (h x n : 𝓞 E) * scaledProduct hy from rfl,map_mul,map_natCast,scaled_val,mul_div_cancel₀ _ (relative_ne n x)]
  have wn : W ≠ 0 := fun e => mass_ne n x (by rw [← ew,e,map_zero])
  have zn : emb E z ≠ 0 := by
    rw [ez]
    exact mul_ne_zero ((signed_weights C).nonzero x) ((signed_weights C).nonzero y)
  have cond (t : 𝓞 E) (dv : z ∣ t * W) : t ∈ contraction P E := by
    rw [divides_iff E _ _ zn,map_mul,ew,ez] at dv
    apply force
    have r := ((dv.mul (dim_integral C y)).mul (isIntegral_natCast (k x n))).mul
      ((test.support x).mp out)
    convert r using 1
    rw [index_weight s x n]
    have dx := (signed_weights C).nonzero x
    have dy := (signed_weights C).nonzero y
    field_simp
  have pp : (contraction P E).IsPrime := Ideal.comap_isPrime (algebraicEmbedding E) P
  obtain ⟨u,un,v,vm,e⟩ := local_fraction pp.ne_top wn cond
  let f := conjugateEmbedding E σ
  rw [eq] at un vm
  refine ⟨f u,un,f v,vm,?_⟩
  change σ (emb E u) * _ = σ (emb E v)
  rw [← map_mul,← ez,← ew,← mul_div_assoc,← map_mul,e,map_mul,mul_div_cancel_left₀ _
    (show emb E W ≠ 0 by rw [ew]; exact mass_ne n x)]

theorem local_vanish (test : ScalarTest s V l b) (pr : l.Prime)
    (out : x ∉ V) (hy : y ∈ piece C n x) (one : SinglePlace (K n) l) :
    ∃ P : Ideal (Zbar), P.IsMaximal ∧ (l : Zbar) ∈ P ∧
      ∀ σ : A, Vanishes P (σ (d x * d y / weight C n x)) := by
  obtain ⟨P,pm,mem,force⟩ := common_prime test pr
  let E := K n
  have pp : (contraction P E).IsPrime := Ideal.comap_isPrime (algebraicEmbedding E) P
  refine ⟨P,pm,mem,fun σ => ?_⟩
  let f := conjugateEmbedding E σ
  have eq := one (contraction P E) (P.comap f) pp (Ideal.comap_isPrime f P)
    (show algebraicEmbedding E (l : 𝓞 E) ∈ P by rwa [map_natCast])
    (show f (l : 𝓞 E) ∈ P by rwa [map_natCast])
  exact local_vanish_at test pm force out hy σ eq

theorem one_place_entry (test : ScalarTest s V l b) (pr : l.Prime)
    (out : x ∉ V) (one : SinglePlace (K n) l) (hy : y ∈ piece C n x) :
    (l : ℤ) ∣ (entry n x y).num := by
  obtain ⟨P,pm,mem,all⟩ := local_vanish test pr out hy one
  obtain ⟨τ,e,_⟩ := entry_projector n x
  apply Vanishes.rational pm pr mem
  rw [e y hy]
  exact vanishing_sum pm.isPrime _ _ (fun j => all (τ j))

theorem one_place_square (test : ScalarTest s V l b) (pr : l.Prime)
    (out : x ∉ V) (one : SinglePlace (K n) l) :
    IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (l : ℂ)^2) := by
  rw [norm_eq C s,← div_pow]
  have dv (y : I) (hy : y ∈ piece C n x) := one_place_entry test pr out one hy
  simpa only [Int.cast_natCast] using
    (content_integral (Int.natCast_ne_zero.mpr pr.ne_zero) dv).pow 2

theorem one_place_survives (test : ScalarTest s V l b) (pr : l.Prime)
    (one : SinglePlace (K n) l) (seen : visible n l x) : x ∈ V := by
  obtain ⟨y,hy,hit⟩ := seen
  exact by_contra fun out => hit (one_place_entry test pr out one hy)

theorem one_place_span (test : ScalarTest s V l b) (pr : l.Prime)
    (one : SinglePlace (K n) l) (x : I) :
    space (piece C n x ∩ V) = space (piece C n x) := by
  refine le_antisymm (space_subset Set.inter_subset_left) ?_
  rw [← visible_span pr n x]
  apply space_subset
  rintro i ⟨mem,seen⟩
  exact ⟨mem,one_place_survives test pr one seen⟩

theorem full_splits (test : ScalarTest s V l b) (pr : l.Prime)
    (out : x ∉ V) (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) :
    ¬ SinglePlace (K n) l := by
  intro one
  have dv := one_place_entry test pr out one ((piece_eq_iff n x x).mp rfl)
  rw [entry_one full,Rat.num_one] at dv
  exact (Nat.prime_iff_prime_int.mp pr).not_dvd_one dv

/-- This applies at any depth, including the terminal adjoint stage. -/
theorem of_single_place (n : ℕ) (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (exclude : ∀ l : ℕ, l.Prime → l^2 ∣ blockSize n x →
      SinglePlace (K n) l ∧ (visible n l x ∨
        ¬ IsIntegral ℤ (squaredNormOfIso ℂ (s x) / (l : ℂ)^2))) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨V,l,b,sub,out,pr,test⟩ := intrinsic_scalar s fail
  obtain ⟨P,pm,mem,block⟩ := block_test test pr
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  have dv := pow_dvd_pow_of_dvd (prime_norm pm pr mem (K n)) 2
  rw [← map_pow] at dv
  obtain ⟨one,seen|prim⟩ := exclude l pr
    (dv.trans (Ideal.absNorm_dvd_absNorm_of_le ((block_subset sub n).trans (block.square n))))
  · exact out (one_place_survives test pr one seen)
  · exact prim (one_place_square test pr out one)

theorem full_of_single_place (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (unique : ∀ l : ℕ, l.Prime → l^2 ∣ blockSize n x → SinglePlace (K n) l) :
    IsIntegral ℤ (D s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  refine of_single_place n s fun l pr dv =>
    ⟨unique l pr dv,Or.inl ⟨x,(piece_eq_iff ..).mp rfl,?_⟩⟩
  rw [entry_one full,Rat.num_one]
  exact (Nat.prime_iff_prime_int.mp pr).not_dvd_one

end CatLib.Frobenius.Tower.OrbitDegree
