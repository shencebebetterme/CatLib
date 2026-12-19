/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:48:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeFraction

/-! # A relative prime power bound for the entire missing block

When automorphisms fixing the smaller field preserve the selected
prime on the stage, each missing denominator ideal lies inside the
extension of the contracted prime of the smaller field. This includes
the ramification multiplicities in the norm bound.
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
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}

omit [Fintype I] in
theorem AtPlace.maximal [NumberField H] (place : AtPlace s b l P) (pr : l.Prime) :
    (contraction P H).IsMaximal := by
  have m : algebraicEmbedding H (l : 𝓞 H) ∈ P := by rw [map_natCast]; exact place.2.1
  have : P.IsPrime := place.1.isPrime
  have hp : (contraction P H).IsPrime := Ideal.comap_isPrime (algebraicEmbedding H) P
  apply hp.isMaximal
  intro z
  exact (Nat.cast_ne_zero.mpr pr.ne_zero : (l : 𝓞 H) ≠ 0)
    (Ideal.mem_bot.mp (z ▸ (show (l : 𝓞 H) ∈ contraction P H from m)))

theorem Clears.relative [NumberField H] {L : Ideal (𝓞 (K n))} (cx : Clears n x L)
    (test : ScalarTest s V l b) (place : AtPlace s b l P) (pr : l.Prime)
    (le : H ≤ K n) (stay : ¬ MovesOver (K n) H P) (out : x ∉ V)
    (f : 𝓞 H →+* 𝓞 (K n)) (inc : ∀ t, emb (K n) (f t) = emb H t) :
    L ≤ (contraction P H).map f := by
  intro w hw
  obtain ⟨r,van,eq⟩ := missing_row test place le stay out
  apply mem_extended f inc (place.maximal pr) (O n x)
    (fun y => r y * d y * (emb (K n) w / d x))
  · intro y hy
    have mem := (mem_filter.mp hy).2
    obtain ⟨u,good,v,hv,e⟩ := (van y mem).2.fraction place.1 (van y mem).1
    obtain ⟨U,_,cy⟩ := denominator_ideal n y
    obtain ⟨t,_,et⟩ := cx.transfer cy mem hw
    refine ⟨u,good,_,Ideal.mul_mem_right t _ (Ideal.mem_map_of_mem f hv),?_⟩
    rw [map_mul,inc,et,← e]
    ring
  · rw [← sum_mul,eq,← mul_div_assoc,mul_div_cancel_left₀ _ ((signed_weights C).nonzero x)]

theorem relative_block (test : ScalarTest s V l b) (place : AtPlace s b l P) (pr : l.Prime)
    (le : H ≤ K n) (stay : ¬ MovesOver (K n) H P) (sub : V ⊆ bad C x) :
    l ^ (finrank ℚ (K n) / finrank ℚ H * 2) ∣ blockSize n x := by
  let : NumberField (K n) := { to_finiteDimensional := finite_stage C n }
  let : NumberField H := { to_finiteDimensional :=
    FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective }
  obtain ⟨f,inc,norm⟩ := extended_norm le (contraction P H)
  have dv := pow_dvd_pow_of_dvd (prime_norm place.1 pr place.2.1 H)
    (finrank ℚ (K n) / finrank ℚ H)
  rw [← norm] at dv
  rw [pow_mul]
  have dv' := pow_dvd_pow_of_dvd dv 2
  rw [← map_pow] at dv'
  refine dv'.trans (Ideal.absNorm_dvd_absNorm_of_le ((block_subset sub n).trans ?_))
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,j,hj,mem,rfl⟩
  obtain ⟨L,_,ci⟩ := denominator_ideal n i
  obtain ⟨U,_,cj⟩ := denominator_ideal n j
  rw [coefficientSum_eq mem,sq]
  exact (mul_le_mul' (ci.relative test place pr le stay hi f inc)
    (cj.relative test place pr le stay hj f inc) : L * U ≤ _) (ci.product_mem cj mem)

end CatLib.Frobenius.Tower.OrbitDegree
