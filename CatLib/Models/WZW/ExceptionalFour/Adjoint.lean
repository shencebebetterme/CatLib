/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:17:30 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalFour.Operator
public import CatLib.Models.WZW.ExceptionalFour.SpinRelation
public import CatLib.Models.WZW.ExceptionalFour.Extension

/-! # The connected étale algebra with vacuum 00 ⊕ 03 at level four in G₂ -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalFour
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- The Clifford quotient increases the multiplicity of the vector
representation. Hence the vacuum cannot be the tensor unit. -/
theorem exists_proper :
    ∃ (A : S) (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧ ¬ Nonempty (A ≅ 𝟙_ S) := by
  obtain ⟨A,m,h,gt⟩ := spin_quotient spin_exists
  refine ⟨A,m,h,?_⟩
  rintro ⟨u⟩
  let v : (V ⊗ V) ⊗ A ≅ V ⊗ V := whiskerLeftIso _ u ≪≫ ρ_ _
  have one : Module.finrank ℂ (V ⟶ V ⊗ V) = 1 := by
    rw [vector_fusion, ite_eq_left (by decide)]
  rw [(Linear.homCongr ℂ (Iso.refl V) v).finrank_eq,one] at gt
  exact lt_irrefl _ gt

/-- The two nonzero coefficients of the Lin–Zheng vacuum are both one. -/
theorem exists_adjoint :
    ∃ (A : S) (_ : MonObj A), IsConnectedEtaleAlgebraObject ℂ A ∧
      ∀ i, multiplicity A i = if i = empty ∨ i = extra then 1 else 0 := by
  obtain ⟨A,m,h,proper⟩ := exists_proper
  refine ⟨A,m,h,?_⟩
  have a0 : multiplicity A empty = 1 := by
    rw [multiplicity,labels_empty]
    exact (Linear.homCongr ℂ (fusionUnitClassRepIso ℂ) (Iso.refl A)).finrank_eq.trans h.2
  let := SimpleClass.fintype ℂ S
  have ae : multiplicity A extra = 1 := by
    have e := (dimensions h).2
    rw [(nontrivial_data A h proper).1] at e
    have sq : multiplicity A extra ^ 2 = 1 := by omega
    exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) (sq.trans (one_pow 2).symm)
  intro i
  split
  · next hi => rcases hi with rfl|rfl <;> assumption
  · next hi =>
      by_contra n
      have t := twistScalar_eq_one_of_occurs ℂ R A (S_positive.twist_eq_id h) (labels i) n
      exact hi ((twist_eq_one_iff i).mp (((quantumModel .G₂ 4).twistScalar_eq i).symm.trans t))

end CatLib.WZW.ExceptionalFour
