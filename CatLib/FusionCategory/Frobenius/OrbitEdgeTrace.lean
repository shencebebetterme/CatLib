/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:35:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitSinglePlace

/-! # Weighted orbit traces at a multiplicity-one edge -/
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
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ}

theorem Vanishes.mul {P : Ideal (Zbar)} {z w : ℂ} (van : Vanishes P z)
    (iw : IsIntegral ℤ w) : Vanishes P (w*z) := by
  obtain ⟨u,h,v,hv,e⟩ := van
  refine ⟨u,h,_,P.mul_mem_left (⟨w,iw⟩ : Zbar) hv,?_⟩
  rw [mul_left_comm,e]
  rfl

theorem entry_full (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (hy : y ∈ piece C n x) :
    (entry n x y : ℂ) = if y = x then 1 else 0 := by
  obtain ⟨_,_,eq⟩ := entry_projector n x
  have e := reads_full full (Pi.single y 1) (entry n x) eq
  have hit : y ∈ O n x := mem_filter.mpr ⟨mem_univ _,hy⟩
  rw [sum_eq_single_of_mem y hit] at e
  · simpa [Pi.single_apply,eq_comm] using e
  intro i _ ne
  simp [ne]

theorem edge_trace (full : (O n x).card ≤ finrank ℚ (orbitSpan n x))
    (ha : a ∈ T n) (hy : y ∈ piece C n x) (ne : y ≠ x) (w : ℂ) :
    ∃ τ : Fin (degree (T n)) → (A),
      (∑ j, (τ j (d a) - w) * τ j (d x * d y / weight C n x)) = (M a y x : ℂ) := by
  obtain ⟨τ,e,_⟩ := entry_projector n x
  refine ⟨τ,?_⟩
  simp only [sub_mul,sum_sub_distrib,← mul_sum,← e y hy,entry_full full hy,ite_eq_right ne,
    mul_zero,sub_zero]
  have hit : x ∈ O n x := mem_filter.mpr ⟨mem_univ _,(piece_eq_iff ..).mp rfl⟩
  calc
    _ = ∑ j, τ j ((∑ i ∈ O n x, (M a y i : ℂ) * d i) * (d x / weight C n x)) := by
      rw [row_on_orbit ha hy]
      apply sum_congr rfl
      intro j _
      rw [← map_mul]
      congr 1
      ring
    _ = ∑ i ∈ O n x, (M a y i : ℂ) * (entry n x i : ℂ) := by
      simp only [sum_mul,map_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [e i (mem_filter.mp hi).2,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [mul_assoc,← mul_div_assoc,mul_comm (d i),map_mul,map_intCast]
    _ = _ := by
      rw [sum_eq_single_of_mem x hit,entry_one full]
      · simp
      intro i hi ix
      rw [entry_full full (mem_filter.mp hi).2,ite_eq_right ix,mul_zero]

theorem edge_separation (test : ScalarTest s V l b) (pr : l.Prime)
    {P : Ideal (Zbar)} (pm : P.IsMaximal) (mem : (l : Zbar) ∈ P)
    (force : ∀ (E : IntermediateField ℚ ℂ) (t : 𝓞 E),
      IsIntegral ℤ (emb E t * D s / b) → t ∈ contraction P E)
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (out : x ∉ V)
    (ha : a ∈ T n) (hy : y ∈ piece C n x) (ne : y ≠ x)
    (hit : ¬ (l : ℤ) ∣ M a y x)
    {w : ℂ} (iw : IsIntegral ℤ w) (two : ∀ σ : A, σ (d a) = d a ∨ σ (d a) = w) :
    ∃ σ : A, σ (d a) = d a ∧
      contraction P (K n) ≠ P.comap (conjugateEmbedding (K n) σ) := by
  by_contra! same
  obtain ⟨τ,eq⟩ := edge_trace full ha hy ne w
  have van : Vanishes P (M a y x : ℂ) := by
    rw [← eq]
    apply vanishing_sum pm.isPrime
    intro j
    rcases two (τ j) with fix|move
    · exact (local_vanish_at test pm force out hy (τ j) (same (τ j) fix)).mul
        (by rw [fix]; exact (dim_integral C a).sub iw)
    · rw [move,sub_self,zero_mul]
      exact ⟨1,fun m => pm.ne_top (P.eq_top_of_isUnit_mem m isUnit_one),0,P.zero_mem,by simp⟩
  have dv := Vanishes.rational (q := (M a y x : ℚ)) pm pr mem (by simpa using van)
  exact hit (by simpa using dv)

end CatLib.Frobenius.Tower.OrbitDegree
