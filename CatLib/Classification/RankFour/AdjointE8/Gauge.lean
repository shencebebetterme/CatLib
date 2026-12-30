/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:00:35 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Rescale
public import CatLib.Classification.RankFour.AdjointE8.Vacuum
public import CatLib.Classification.RankFour.AdjointE8.Pentagon
public import CatLib.Classification.RankFour.AdjointE8.Rigidity

/-! # Removing both trivalent gauges and the residual sign -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open Limits TensorRightComparison
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {A Y : C}


namespace Splitting
open Diagram
variable (S : Splitting A Y) {M N : Coefficients} {y : ℂ}

set_option maxHeartbeats 1800000

theorem equations [Simple A] [Simple Y] [Simple (A ⊗ Y)]
    (H : S.diagram.Recouples M) : M.Equations := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  exact H.equations (identity_ne_zero (unit C) (id_nonzero _))
    (identity_ne_zero (atom A) (id_nonzero _)) (identity_ne_zero (atom Y) (id_nonzero _))
    (identity_ne_zero (prod (atom A) (atom Y)) (id_nonzero _))

/-- If the two new scales square to the two non-vacuum entries then those
entries become one. The vacuum-to-vacuum entry does not move. -/
private theorem gauge [Simple Y] (s t : ℂˣ) (hs : (s : ℂ)^2 = M.b01) (ht : (t : ℂ)^2 = M.b02)
    (H : S.diagram.Triple M) (G : (S.rescale s t).diagram.Triple N) :
    M.b00 = N.b00 ∧ N.b01 = 1 ∧ N.b02 = 1 := by
  let J := S.diagram
  have E := G.b0
  simp only [L₀,L₁,L₂,rescale_single,rescale_mixed,rescale_vacuum,rescale_cup,
    Functor.whiskerLeft_smul,Functor.whiskerRight_smul,Linear.smul_comp,Linear.comp_smul,
    smul_smul] at E
  have E' : M.b00 • J.L₀ + M.b01 • J.L₁ + M.b02 • J.L₂ =
      N.b00 • J.L₀ + (N.b01*((s : ℂ)*s)) • J.L₁ + (N.b02*((t : ℂ)*t)) • J.L₂ :=
    H.b0.symm.trans E
  rw [← sq,← sq,hs,ht] at E'
  have ne := identity_ne_zero (atom Y) (id_nonzero _)
  have h := J.independentL ne (M.b00-N.b00) (M.b01-N.b01*M.b01) (M.b02-N.b02*M.b02) (by
    simp only [sub_smul,sub_add_sub_comm]
    exact sub_eq_zero.mpr E')
  refine ⟨sub_eq_zero.mp h.1,?_,?_⟩
  · apply mul_right_cancel₀ (show M.b01 ≠ 0 by rw [← hs]; simp)
    rw [one_mul]
    exact (sub_eq_zero.mp h.2.1).symm
  · apply mul_right_cancel₀ (show M.b02 ≠ 0 by rw [← ht]; simp)
    rw [one_mul]
    exact (sub_eq_zero.mp h.2.2).symm

private theorem root (x : ℂ) (nx : x ≠ 0) : ∃ u : ℂˣ, (u : ℂ)^2 = x := by
  obtain ⟨u,h⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < (2 : ℕ))
  exact ⟨Units.mk0 u (by rintro rfl; simp at h; exact nx h.symm),h⟩

theorem normalize [Simple A] [Simple Y] [Simple (A ⊗ Y)] (D : CubeRanks A Y)
    (H : S.diagram.Recouples M) (h : M.Dimensions y) :
    ∃ (T : Splitting A Y) (N : Coefficients), T.diagram.Recouples N ∧ N.Reduced y ∧ N.z = M.z := by
  obtain ⟨ns,nt⟩ := (S.equations H).normalizable h
  obtain ⟨s,hs⟩ := root _ ns
  obtain ⟨t,ht⟩ := root _ nt
  let T := S.rescale s t
  have g : T.diagram.Golden M.a := ⟨H.toGolden.unit,H.move,H.stay⟩
  obtain ⟨N,G,na,nz⟩ := T.recouples D (S.rescale_central s t H.toCentral) g
  obtain ⟨b,a,c⟩ := S.gauge s t hs ht H.triple G.triple
  refine ⟨T,N,G,⟨T.equations G,?_,a,c⟩,nz⟩
  exact ⟨na.symm ▸ h.golden,by rw [na,nz]; exact h.crossing,
    by rw [na]; exact h.product, by rw [← b]; exact h.square_loop⟩

end Splitting

end CatLib.RankFour.AdjointE8
