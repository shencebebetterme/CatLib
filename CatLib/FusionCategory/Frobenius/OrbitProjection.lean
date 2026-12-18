/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:45:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SignedOrthogonality

/-! # Reading rational relations from the Galois trace on an orbit -/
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


/-- Rational trace of the orbit matrix coefficient, extended by zero. -/
def entry (n : ℕ) (x y : I) : ℚ :=
  if hy : y ∈ piece C n x then
    Algebra.trace ℚ (K n) ⟨_, (K n).div_mem (product_mem hy) (mass_mem n x)⟩
  else 0

theorem entry_projector (n : ℕ) (x : I) :
    ∃ (τ : Fin (degree (T n)) → (A)),
      (∀ y ∈ piece C n x, (entry n x y : ℂ) = ∑ j, τ j (d x * d y / weight C n x)) ∧
      (∑ y ∈ O n x, (entry n x y : ℂ) * d y) = d x := by
  let E := K n
  let := finite_stage C n
  let J := E →ₐ[ℚ] ℂ
  have size : Fintype.card J = Fintype.card (Fin (degree (T n))) := by
    rw [Fintype.card_fin,Fintype.card_eq_nat_card,← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,← field_degree (closed_stage (B) n)]
  let g := (Fintype.equivOfCardEq size).symm
  choose σ ext using fun j : J => extend_complex_embedding E j
  have hr (y : I) (hy : y ∈ piece C n x) : (entry n x y : ℂ) =
      ∑ j : J, σ j (d x * d y / weight C n x) := by
    let z : E := ⟨_, E.div_mem (product_mem hy) (mass_mem n x)⟩
    rw [entry,dite_eq_left hy]
    change algebraMap ℚ ℂ (Algebra.trace ℚ E z) = _
    rw [trace_eq_sum_embeddings]
    exact sum_congr rfl fun j _ => (ext j z).symm
  refine ⟨σ ∘ g,fun y hy => (hr y hy).trans (Equiv.sum_comp g
    (fun j => σ j (d x * d y / weight C n x))).symm,?_⟩
  calc
    _ = ∑ j : J, ∑ y ∈ O n x, σ j (d x * d y / weight C n x) * d y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      rw [hr _ (mem_filter.mp hy).2,sum_mul]
    _ = _ := by
      rw [sum_eq_single E.val]
      · have same (y : I) (hy : y ∈ O n x) :
            σ E.val (d x * d y / weight C n x) = d x * d y / weight C n x :=
          ext E.val ⟨_, E.div_mem (product_mem (mem_filter.mp hy).2) (mass_mem n x)⟩
        calc
          _ = (d x / weight C n x) * (∑ y ∈ O n x, d y ^ 2) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro y hy
            rw [same y hy]
            ring
          _ = _ := div_mul_cancel₀ _ (mass_ne n x)
      · intro j _ ne
        have moved : ∃ a ∈ T n, σ j (d a) ≠ d a := by
          by_contra! fixed
          apply ne
          apply adjoin_algHom_ext ℚ
          rintro _ ⟨i,rfl⟩
          let u : E := ⟨_, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
          exact (ext j u).symm.trans (fixed i.val (mem_filter.mp i.property).2)
        obtain ⟨a,ha,mv⟩ := moved
        calc
          _ = σ j (d x / weight C n x) * (∑ y ∈ O n x, σ j (d y) * d y) := by
            rw [mul_sum]
            apply sum_congr rfl
            intro y _
            rw [map_div₀,map_mul,map_div₀]
            ring
          _ = 0 := by rw [orthogonal _ ha mv, mul_zero]
      · simp


theorem projector (n : ℕ) (x : I) :
    ∃ (τ : Fin (degree (T n)) → (A)) (r : I → ℚ),
      (∀ y ∈ piece C n x, (r y : ℂ) = ∑ j, τ j (d x * d y / weight C n x)) ∧
      (∑ y ∈ O n x, (r y : ℂ) * d y) = d x := by
  obtain ⟨τ,hr,eq⟩ := entry_projector n x
  exact ⟨τ,entry n x,hr,eq⟩

/-- Any rational expression for the target dimension in this orbit has
the prescribed integer value when evaluated on the row. -/
def Reads (n : ℕ) (x : I) (z : I → ℤ) : Prop :=
  ∀ r : I → ℚ, (∑ y ∈ O n x, (r y : ℂ) * d y) = d x →
    (∑ y ∈ O n x, (r y : ℂ) * z y) = (z x : ℂ)

theorem reads_full
    (full : (O n x).card ≤ finrank ℚ (orbitSpan n x)) (z : I → ℤ) :
    Reads n x z := by
  intro r eq
  let S := O n x
  let w (i : S) := d i.val
  have ind : LinearIndependent ℚ w := independent (U := piece C n x) full
  let b : S := ⟨x,mem_filter.mpr ⟨mem_univ _,(piece_eq_iff n x x).mp rfl⟩⟩
  have v : (fun i : S => r i.val) = Pi.single b (1 : ℚ) := by
    apply linearIndependent_iff_injective_fintypeLinearCombination.mp ind
    rw [Fintype.linearCombination_apply_single,one_smul]
    simp only [Fintype.linearCombination_apply,Rat.smul_def,w]
    exact (sum_subtype S (by simp : ∀ j, j ∈ S ↔ j ∈ S)
      (fun i => (r i : ℂ) * d i)).symm.trans eq
  rw [sum_subtype S (by simp : ∀ j, j ∈ S ↔ j ∈ S)]
  change (∑ i : S, ((fun j : S => r j.val) i : ℂ) * z i.val) = _
  rw [v]
  rw [sum_eq_single b]
  · simp [b]
  · intro i _ ne
    simp [ne]
  · simp

theorem resolution {z : I → ℤ} (read : Reads n x z) :
    ∃ τ : Fin (degree (T n)) → (A),
      (z x : ℂ) = ∑ j, τ j (d x * (∑ y ∈ O n x, (z y : ℂ) * d y) / weight C n x) := by
  obtain ⟨τ,r,hr,eq⟩ := projector n x
  refine ⟨τ,?_⟩
  rw [← read r eq]
  simp only [mul_sum,sum_div,map_sum]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i hi
  rw [hr i (mem_filter.mp hi).2,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_div₀,map_div₀,map_mul,map_mul,map_mul,map_intCast]
  ring

end CatLib.Frobenius.Tower.OrbitDegree
