/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:26:10 +08:00
-/
module

public import CatLib.FusionRing.NearIntegral.Characters

/-! # The complementary subring and its Perron element -/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData.IsNearIntegralAt
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {I A : Type*} [Fintype I] [Ring A] {B : BasedRingData I A} {ρ : I}
    (h : B.IsNearIntegralAt ρ) (hu : B.IsUnital)
local notation "b" => B.basis

include h in
theorem closed_mul {x y : A} (hx : B.basis.repr x ρ = 0) (hy : B.basis.repr y ρ = 0) :
    B.basis.repr (x * y) ρ = 0 := by
  rw [← B.basis.sum_repr x,← B.basis.sum_repr y]
  simp only [sum_mul,mul_sum,map_sum,Finsupp.finsetSum_apply]
  apply sum_eq_zero
  intro j _
  apply sum_eq_zero
  intro i _
  by_cases hi : i = ρ
  · subst i; simp [hx]
  by_cases hj : j = ρ
  · subst j; simp [hy]
  have e : B.basis.repr (b i * b j) ρ = 0 := h.closed i j hi hj
  simp only [smul_mul_assoc,mul_smul_comm,map_zsmul,Finsupp.smul_apply,e,smul_zero]

/-- The fusion subring supported away from the exceptional basis vector. -/
def complement (h : B.IsNearIntegralAt ρ) (hu : B.IsUnital) : Subring A where
  carrier := {x | B.basis.repr x ρ = 0}
  zero_mem' := by simp
  one_mem' := by
    obtain ⟨i,hi⟩ := show ∃ i, B.basis i = 1 from hu
    have ne : i ≠ ρ := fun e => h.nonunit (e ▸ hi)
    simp [← hi,Finsupp.single_eq_of_ne ne.symm]
  add_mem' := by
    intro a c ha hb
    change B.basis.repr a ρ = 0 at ha
    change B.basis.repr c ρ = 0 at hb
    simp [ha,hb]
  neg_mem' := by
    intro x hx
    change B.basis.repr x ρ = 0 at hx
    simp [hx]
  mul_mem' := fun hx hy => h.closed_mul hx hy

/-- Delete the exceptional coordinate. The projection is only additive. -/
def project : A →+ h.complement hu where
  toFun x := ⟨x - B.basis.repr x ρ • b ρ,by
    change B.basis.repr _ ρ = 0
    rw [map_sub,map_zsmul]
    simp⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [add_smul]; abel

theorem coe_project (x : A) :
    (h.project hu x : A) = x - B.basis.repr x ρ • b ρ := rfl

@[simp] theorem project_exceptional : h.project hu (b ρ) = 0 := by
  apply Subtype.ext
  simp [coe_project]

@[simp] theorem project_coe (x : h.complement hu) : h.project hu x = x := by
  have hx : B.basis.repr (x : A) ρ = 0 := x.property
  apply Subtype.ext
  simp [coe_project,hx]

theorem project_basis {i : I} (hi : i ≠ ρ) : (h.project hu (b i) : A) = b i := by
  simp [coe_project,Finsupp.single_eq_of_ne hi.symm]

/-- The ordinary part of the exceptional square is the unnormalized
regular element of the subring. -/
def regularPart : h.complement hu := h.project hu (b ρ * b ρ)

theorem regularPart_coeff {i : I} (hi : i ≠ ρ) :
    (B.basis.repr (h.regularPart hu : A) i : ℝ) = B.fpDim (b i) := by
  rw [regularPart,coe_project]
  rw [map_sub,map_zsmul]
  simp [Finsupp.single_eq_of_ne hi]
  exact h.square_coeff hu hi

theorem regularPart_left {i : I} (hi : i ≠ ρ) :
    h.project hu (b i) * h.regularPart hu = B.coeff i ρ ρ • h.regularPart hu := by
  apply Subtype.ext
  change (h.project hu (b i) : A) * (h.regularPart hu : A) =
    B.coeff i ρ ρ • (h.regularPart hu : A)
  rw [h.project_basis hu hi,regularPart,coe_project,mul_sub,← mul_assoc,
    mul_smul_comm,h.mul_exceptional hi,smul_mul_assoc,smul_sub,smul_comm]

theorem project_mul {i j : I} (hi : i ≠ ρ) (hj : j ≠ ρ) :
    h.project hu (b i * b j) = h.project hu (b i) * h.project hu (b j) := by
  apply Subtype.ext
  have e : B.basis.repr (b i * b j) ρ = 0 := h.closed i j hi hj
  rw [Subring.coe_mul,h.project_basis hu hi,h.project_basis hu hj,coe_project,e,zero_smul,sub_zero]

end CatLib.BasedRingData.IsNearIntegralAt
