/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:56:34 +08:00
-/
module

public import CatLib.LinearAlgebra.PositiveEigenline
public import CatLib.TensorCategory.Condensation.SchurIrreducible

/-! # Normalizing a multiplicity-free algebra by a positive convolution idempotent

The positive Perron eigenvector of right convolution by the identity
spans a left ideal for convolution. Its square is therefore a positive
multiple of itself. Rescaling gives an idempotent which is invertible
for ordinary composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096

namespace Coordinates

variable {I : Type*} {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    [CStarCategory C] {A : C} (E : Coordinates I A) {v : I → ℂ}

theorem iso_of_positive (hv : ∀ i, 0 < v i) : IsIso (E.eval v) := by
  have h : v * v⁻¹ = 1 := funext fun i => mul_inv_cancel₀ (hv i).ne'
  exact ⟨E.eval v⁻¹,by rw [← E.mul,mul_comm,h,E.one],by rw [← E.mul,h,E.one]⟩

theorem positive_of_mono (hv : Positive (E.eval v)) [Mono (E.eval v)] (i : I) : 0 < v i := by
  refine lt_of_le_of_ne ((E.positive_iff _).mp hv i) ?_
  intro z
  let p : I → ℂ := Pi.single i (1 : ℂ)
  have u : v * p = 0 := by
    ext1 j
    by_cases h : j = i
    · subst j
      simp [z.symm]
    · simp [p,h]
  have e : E.eval p = 0 := (cancel_mono (E.eval v)).mp (by rw [← E.mul,u,map_zero,zero_comp])
  have k := congrFun (E.eval.injective (e.trans (map_zero E.eval).symm)) i
  simp [p] at k

end Coordinates

variable {C : Type*} [Category* C] [UFC C] {A : C} [MonObj A] [Simple (RightModules.regular A)]

namespace Coordinates
variable {I : Type*} (E : Coordinates I A)

/-- Convolution on the right with the identity morphism in a system of
orthogonal idempotent coordinates. -/
def transfer : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
  E.eval.symm.toLinearMap.comp (((product A).flip (𝟙 A)).comp E.eval.toLinearMap)

omit [Simple (RightModules.regular A)] in
theorem transfer_eq (x : I → ℂ) :
    E.eval (E.transfer x) = convolution (E.eval x) (𝟙 A) :=
  E.eval.apply_symm_apply _

theorem transfer_positive (j i : I) : 0 < E.transfer (Pi.single j 1) i := by
  let v : I → ℂ := Pi.single j (1 : ℂ)
  have p : Positive (E.eval v) :=
    (E.positive_iff _).mpr (fun k => by simp [v,Pi.single_apply]; split <;> simp)
  have n : E.eval v ≠ 0 := by
    intro h
    have e := congrFun (E.eval.injective (h.trans (map_zero E.eval).symm)) j
    simp [v] at e
  have mon : Mono (E.eval (E.transfer v)) := by
    rw [transfer_eq]
    exact convolution_strict p n
  apply E.positive_of_mono (v := E.transfer v) _ i
  rw [transfer_eq]
  exact positive p ⟨𝟙 A,by simp⟩

variable [Fintype I] [Nonempty I]
include E

theorem exists_idempotent :
    ∃ x : A ⟶ A, Positive x ∧ IsIso x ∧ convolution x x = x := by
  obtain ⟨r,v,_,pv,ev,unique⟩ := PositiveMatrix.positive_eigenline E.transfer E.transfer_positive
  let x := E.eval v
  have px : Positive x := (E.positive_iff _).mpr (fun i => (pv i).le)
  let ix : IsIso x := E.iso_of_positive pv
  let y := E.eval.symm (convolution x x)
  have xy : E.eval y = convolution x x := E.eval.apply_symm_apply _
  have iy : IsIso (E.eval y) := xy.symm ▸ convolution_iso px px
  have py : Positive (E.eval y) := xy.symm ▸ positive px px
  have ny : y ≠ 0 := fun e => (E.positive_of_mono py (Classical.arbitrary I)).ne'
    (by rw [e]; rfl)
  have e : convolution x (𝟙 A) = (r : ℂ) • x := by rw [← E.transfer_eq,ev,map_smul]
  have ey : E.transfer y = (r : ℂ) • y := by
    apply E.eval.injective
    rw [transfer_eq,map_smul,xy,convolution_assoc,e,convolution_smul]
  obtain ⟨c,hc,cv⟩ := unique y ((E.positive_iff _).mp py) ny ey
  have sq : convolution x x = (c : ℂ) • x := by rw [← xy,cv,map_smul]
  let z := (c : ℂ)⁻¹ • v
  have pz (i) : 0 < z i := by
    have c' : 0 < (c : ℂ)⁻¹ := by
      rw [← Complex.ofReal_inv]
      exact Complex.pos_iff.mpr ⟨inv_pos.mpr hc,rfl⟩
    exact mul_pos c' (pv i)
  refine ⟨E.eval z,(E.positive_iff _).mpr (fun i => (pz i).le),E.iso_of_positive pz,?_⟩
  have nc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [show E.eval z = (c : ℂ)⁻¹ • x from map_smul E.eval _ _,smul_convolution,
    convolution_smul,sq,inv_smul_smul₀ nc]

end Coordinates
end CatLib.QuantumSchur
