/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:41:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitSinglePlace

/-! # The orbit trace over an arbitrary intermediate field

Orthogonality only needs the identity embedding and embeddings moving
some actor dimension. Restricting to embeddings over H therefore
recovers the same dimension vector, with coefficients in H.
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

theorem project_scalar {P : Ideal (Zbar)} (pr : P.IsPrime) (le : H ≤ K n)
    {v : ℂ} (mem : ∀ y ∈ piece C n x, v * d y ∈ K n)
    (van : ∀ y ∈ piece C n x, ∀ σ : A, H ≤ fixedBy σ →
      Vanishes P (σ (v * d y / weight C n x))) :
    ∃ r : I → ℂ, (∀ y ∈ piece C n x, r y ∈ H ∧ Vanishes P (r y)) ∧
      (∑ y ∈ O n x, r y * d y) = v := by
  let E := IntermediateField.extendScalars le
  let : FiniteDimensional ℚ (K n) := finite_stage C n
  let : FiniteDimensional ℚ E := finite_stage C n
  let : FiniteDimensional H E := FiniteDimensional.right ℚ H E
  let J := E →ₐ[H] ℂ
  choose σ ext using fun j : J => extend_complex_embedding (K n) (j.restrictScalars ℚ)
  have fixes (j : J) : H ≤ fixedBy (σ j) := by
    intro z hz
    let t : H := ⟨_,hz⟩
    exact (ext j (algebraMap H E t)).trans (j.commutes t)
  let r := fun y : I => ∑ j : J, σ j (v * d y / weight C n x)
  refine ⟨r,fun y hy => ⟨?_,vanishing_sum pr _ _ (fun j => van y hy _ (fixes j))⟩,?_⟩
  · let z : E := ⟨_,(K n).div_mem (mem y hy) (mass_mem n x)⟩
    have eq : r y = algebraMap H ℂ (Algebra.trace H E z) := by
      rw [trace_eq_sum_embeddings]
      exact sum_congr rfl fun j _ => ext j z
    rw [eq]
    exact (Algebra.trace H E z).property
  simp only [r,sum_mul]
  rw [sum_comm,sum_eq_single E.val]
  · have same (y : I) (hy : y ∈ O n x) :
        σ E.val (v * d y / weight C n x) = v * d y / weight C n x :=
      ext E.val ⟨_,(K n).div_mem (mem y (mem_filter.mp hy).2) (mass_mem n x)⟩
    calc
      _ = (v / weight C n x) * (∑ y ∈ O n x, d y ^ 2) := by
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
      have eq : j.restrictScalars ℚ = (K n).val := by
        apply adjoin_algHom_ext ℚ
        rintro _ ⟨i,rfl⟩
        let u : K n := ⟨_, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩
        exact (ext j u).symm.trans (fixed i.val (mem_filter.mp i.property).2)
      exact AlgHom.ext fun t => DFunLike.congr_fun eq t
    obtain ⟨a,ha,mv⟩ := moved
    calc
      _ = σ j (v / weight C n x) * (∑ y ∈ O n x, σ j (d y) * d y) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro y _
        rw [map_div₀,map_mul,map_div₀]
        ring
      _ = 0 := by rw [orthogonal _ ha mv,mul_zero]
  · simp

theorem relative_projection {P : Ideal (Zbar)} (pr : P.IsPrime) (le : H ≤ K n)
    (van : ∀ y ∈ piece C n x, ∀ σ : A, H ≤ fixedBy σ →
      Vanishes P (σ (d x * d y / weight C n x))) :
    ∃ r : I → ℂ, (∀ y ∈ piece C n x, r y ∈ H ∧ Vanishes P (r y)) ∧
      (∑ y ∈ O n x, r y * d y) = d x := by
  exact project_scalar pr le (fun _ hy => product_mem hy) van

end CatLib.Frobenius.Tower.OrbitDegree
