/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:46:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RelativeSurvivors
public import CatLib.FusionCategory.Frobenius.OrbitIdealTest
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-! # Descent of local coefficients to the smaller ring of integers -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

set_option synthInstance.maxHeartbeats 130000
open Residue
local notation "Zbar" => integralClosure ℤ ℂ
variable {H : IntermediateField ℚ ℂ}
open scoped NumberField
variable {P : Ideal (integralClosure ℤ ℂ)} {E : IntermediateField ℚ ℂ}


theorem Vanishes.fraction [NumberField H] (pm : P.IsMaximal) {z : ℂ}
    (hz : z ∈ H) (van : Vanishes P z) :
    ∃ u ∉ contraction P H, ∃ v ∈ contraction P H, emb H u * z = emb H v := by
  obtain ⟨c,a,ha,eq⟩ := IsFractionRing.div_surjective (𝓞 H) (⟨z,hz⟩ : H)
  have ha := nonZeroDivisors.ne_zero ha
  have ne : emb H a ≠ 0 := (map_ne_zero_iff _ (injective H)).mpr ha
  have e : emb H c = z * emb H a := by
    have ee : z = emb H c / emb H a := congrArg (algebraMap H ℂ) eq.symm |>.trans (map_div₀ _ _ _)
    exact ((eq_div_iff ne).mp ee).symm
  have force (t : 𝓞 H) (dv : c ∣ t * a) : t ∈ contraction P H := by
    obtain ⟨k,hk⟩ := dv
    have et : emb H t = z * emb H k := by
      apply mul_right_cancel₀ ne
      rw [← map_mul,hk,map_mul,e]
      ring
    obtain ⟨u,hu,v,hv,ev⟩ := van
    have ec : u * algebraicEmbedding H t = v * algebraicEmbedding H k := by
      apply Subtype.ext
      change (u : ℂ) * emb H t = (v : ℂ) * emb H k
      rw [et,← mul_assoc,ev]
    exact (pm.isPrime.mem_or_mem (ec.symm ▸ P.mul_mem_right (algebraicEmbedding H k) hv :
      u * algebraicEmbedding H t ∈ P)).resolve_left hu
  have pr : (contraction P H).IsPrime := Ideal.comap_isPrime (algebraicEmbedding H) P
  obtain ⟨u,hu,v,hv,ev⟩ := local_fraction pr.ne_top ha force
  refine ⟨u,hu,v,hv,mul_right_cancel₀ ne ?_⟩
  rw [mul_assoc,← e,← map_mul,ev,map_mul,mul_comm]


theorem mem_extended (f : 𝓞 H →+* 𝓞 E) (inc : ∀ t, emb E (f t) = emb H t)
    {Q : Ideal (𝓞 H)} (qm : Q.IsMaximal) {w : 𝓞 E} {ι : Type*} (S : Finset ι) (g : ι → ℂ)
    (localEq : ∀ i ∈ S, ∃ u ∉ Q, ∃ v ∈ Q.map f, emb H u * g i = emb E v)
    (eq : (∑ i ∈ S, g i) = emb E w) : w ∈ Q.map f := by
  choose! u good v mem prod using localEq
  let r := ∏ i ∈ S, u i
  have out : r ∉ Q := by
    have : Q.IsPrime := qm.isPrime
    intro hit
    obtain ⟨i,hi,h⟩ := Ideal.IsPrime.prod_mem_iff.mp hit
    exact good i hi h
  have scaled : f r * w ∈ Q.map f := by
    have aux (i) (hi : i ∈ S) : ∃ t ∈ Q.map f, emb H r * g i = emb E t := by
      obtain ⟨k,hk⟩ := dvd_prod_of_mem u hi
      exact ⟨_,(Q.map f).mul_mem_left (f k) (mem i hi),by
        rw [map_mul,inc,← prod i hi,← mul_assoc,← map_mul,mul_comm k,← hk]⟩
    choose! t ht et using aux
    have e : f r * w = ∑ i ∈ S, t i := by
      apply injective E
      rw [map_mul,inc,← eq,mul_sum,map_sum]
      exact sum_congr rfl et
    rw [e]
    exact Ideal.sum_mem _ ht
  have top : Q ⊔ Ideal.span {r} = ⊤ :=
    qm.1.2 _ (lt_of_le_not_ge le_sup_left fun le =>
      out (le (Submodule.mem_sup_right (Ideal.subset_span rfl))))
  obtain ⟨t,ht,a,ha,one⟩ := Submodule.mem_sup.mp
    (show (1 : 𝓞 H) ∈ Q ⊔ Ideal.span {r} by rw [top]; trivial)
  obtain ⟨k,rfl⟩ := Ideal.mem_span_singleton.mp ha
  have e : f t * w + f k * (f r * w) = w := by
    rw [← mul_assoc,← map_mul,mul_comm k,← add_mul,← map_add,one,map_one,one_mul]
  exact e ▸ (Q.map f).add_mem ((Q.map f).mul_mem_right _ (Ideal.mem_map_of_mem f ht))
    ((Q.map f).mul_mem_left _ scaled)

theorem extended_norm [NumberField H] [NumberField E] (le : H ≤ E) (Q : Ideal (𝓞 H)) :
    ∃ f : 𝓞 H →+* 𝓞 E, (∀ t, emb E (f t) = emb H t) ∧
      Ideal.absNorm (Q.map f) = Ideal.absNorm Q ^ (finrank ℚ E / finrank ℚ H) := by
  let F := IntermediateField.extendScalars le
  let : NumberField F := { to_finiteDimensional := inferInstanceAs (FiniteDimensional ℚ E) }
  let : FiniteDimensional H F := FiniteDimensional.right ℚ H F
  refine ⟨algebraMap (𝓞 H) (𝓞 F),fun t => rfl,?_⟩
  have e : finrank ℚ E / finrank ℚ H = finrank (𝓞 H) (𝓞 F) := by
    change finrank ℚ F / _ = _
    rw [← finrank_mul_finrank ℚ H F,Nat.mul_div_cancel_left _ (finrank_pos (R := ℚ) (M := H)),
      IsFractionRing.finrank_eq (𝓞 H) H (𝓞 F) F]
  rw [e]
  exact Ideal.absNorm_algebraMap (𝓞 H) (𝓞 F) Q

end CatLib.Frobenius.Tower.OrbitDegree