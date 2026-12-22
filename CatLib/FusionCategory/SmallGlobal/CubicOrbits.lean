/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 20:58:54 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicFrame

/-! # Two signed triples of labels -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Frame
variable (H : Frame r)
local notation "x" => d H.b
local notation "τ" => H.σ

def step (a : L) : Fin 3 → L := ![a,H.π a,H.π (H.π a)]
def phase (a : L) : Fin 3 → ℂ := ![1,H.ε a,H.ε a * H.ε (H.π a)]
def aut : Fin 3 → ℂ ≃ₐ[ℚ] ℂ := ![AlgEquiv.refl,τ,τ*τ]

abbrev A := H.step u
abbrev B := H.step H.b
abbrev q (i : Fin 3) := H.aut i (d H.b)

theorem phase_sign (a : L) (i : Fin 3) : H.phase a i = 1 ∨ H.phase a i = -1 := by
  fin_cases i
  · exact .inl rfl
  · exact H.sign a
  rcases H.sign a with h|h <;> rcases H.sign (H.π a) with k|k <;> simp [phase,h,k]

theorem phase_sq (a : L) (i : Fin 3) : H.phase a i ^ 2 = 1 :=
  sq_eq_one_iff.mpr (H.phase_sign a i)

theorem signed (a l : L) (i : Fin 3) : S (H.step a i) l = H.phase a i * H.aut i (S a l) := by
  have e (j) : S (H.π j) l = H.ε j * τ (S j l) := by
    rw [H.move,← mul_assoc,← sq,sq_eq_one_iff.mpr (H.sign j),one_mul]
  fin_cases i
  · exact (one_mul _).symm
  · exact e a
  change S (H.π (H.π a)) l = H.ε a * H.ε (H.π a) * τ (τ (S a l))
  rw [e,e,map_mul]
  rcases H.sign a with h|h <;> simp [h]

theorem dim_step (a : L) (i : Fin 3) : d (H.step a i) = H.phase a i * H.aut i (d a) := by
  have e := H.signed a u i
  rw [sMatrix_swap r _ u,sMatrix_swap r a u,sMatrix_vacuum_over,sMatrix_vacuum_over] at e
  exact e

omit [Fintype L] in
theorem unit_dim : d u = 1 :=
  (congrArg (TensorCategory.unitEndEquiv (C:=C) (k:=ℂ)).symm
    (pivotalDimension_iso r.toBraidingTwist.toPivotal (fusionUnitClassRepIso ℂ))).trans
    (pivotalDimension_unit _)

theorem dim_A (i : Fin 3) : d (H.A i) = H.phase u i := by
  rw [A,H.dim_step,unit_dim,map_one,mul_one]

theorem entry_A (i : Fin 3) (l : L) : S (H.A i) l = H.phase u i * H.aut i (d l) := by
  rw [A,H.signed,sMatrix_vacuum_over]

theorem entry_AA (i j : Fin 3) : S (H.A i) (H.A j) = H.phase u i * H.phase u j := by
  rw [H.entry_A,H.dim_A]
  rcases H.phase_sign u j with e|e <;> simp [e]

theorem distinct : Function.Injective fun i : Fin 3 => H.q i ^ 2 := by
  have a := H.orbit
  have b := H.orbit₂
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | (simp [q,aut,← map_pow] at e; exact False.elim (by first | exact a e | exact a e.symm | exact b e | exact b e.symm))

theorem nontrivial (i : Fin 3) : H.q i ^ 2 ≠ 1 := by
  intro e
  rw [q,← map_pow] at e
  have ne := H.orbit
  rw [(map_eq_one_iff _ (H.aut i).injective).mp e,map_one] at ne
  exact ne rfl

theorem B_sq (i : Fin 3) : d (H.B i) ^ 2 = H.q i ^ 2 := by
  rw [B,H.dim_step,mul_pow,H.phase_sq,one_mul]

theorem separated (i j : Fin 3) : H.A i ≠ H.B j := by
  intro e
  apply H.nontrivial j
  rw [← H.B_sq,← e,H.dim_A,H.phase_sq]

theorem injective : Function.Injective (Sum.elim H.A H.B) := by
  rintro (i|i) (j|j) e
  · change H.A i = H.A j at e
    apply congrArg Sum.inl
    apply H.distinct
    have h := congrArg (fun a => S a H.b ^ 2) e
    simp only [H.entry_A,mul_pow,H.phase_sq,one_mul] at h
    exact h
  · exact (H.separated i j e).elim
  · exact (H.separated j i e.symm).elim
  apply congrArg Sum.inr
  apply H.distinct
  change H.q i ^ 2 = H.q j ^ 2
  rw [← H.B_sq,← H.B_sq]
  exact congrArg (fun a => d a ^ 2) e

def labels : Fin 3 ⊕ Fin 3 ≃ L := Equiv.ofBijective _ <|
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨H.injective,by simp [H.size]⟩

theorem sum (v : L → ℂ) : ∑ l, v l = (∑ i, v (H.A i)) + (∑ i, v (H.B i)) := by
  rw [← Equiv.sum_comp H.labels,Fintype.sum_sum_type]
  rfl

end Frame
end CatLib.SmallGlobal.Cubic
