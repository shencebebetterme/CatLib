/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Hierarchy
public import CatLib.FusionCategory.Sphericalization.Diagonal

/-! # Theorem C, realization by diagonal condensation -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory BalancedCover
set_option backward.isDefEq.respectTransparency false

section Diagonal
variable (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (Γ : Type) [Group Γ] [Finite Γ] (c : Γ) (hc : c ^ 2 = 1) (cent : ∀ g, Commute c g)

local notation "E" => diagonal C Γ c hc cent

/-- Theorem C for the explicit category of modules over the diagonal algebra. -/
theorem theorem_C :
    Nat.card (SimpleClass E) = Nat.card Γ * Nat.card (SimpleClass C) ∧
    pivotalHeight E = min (pivotalHeight C) (twoHeight (Abelianization.of c)) ∧
    ∃ e : markedGroup E ≃* markedGroup C × Γ, e (signDegree E) = (signDegree C, c) :=
  let D := markedProduct C Γ c hc cent
  ⟨D.rank, D.height, D.grading, D.grading_sign⟩

/-- Theorem C with a nonpivotal input having trivial ordinary grading group. -/
theorem theorem_C_trivial [Subsingleton (semisimpleUniversalGradingGroup ℂ C)]
    (hn : ¬ AdmitsPivotalStructure C) :
    letI : (Subgroup.zpowers c).Normal := Subgroup.normal_of_le_center
      (Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun g => (cent g).symm))
    (∃ e : markedGroup E ≃* Γ, e (signDegree E) = c) ∧
    Nonempty (semisimpleUniversalGradingGroup ℂ E ≃* Γ ⧸ Subgroup.zpowers c) := by
  let D := markedProduct C Γ c hc cent
  let : (Subgroup.zpowers c).Normal := Subgroup.normal_of_le_center
    (Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun g => (cent g).symm))
  exact ⟨⟨D.gradingOfTrivial hn, D.gradingOfTrivial_sign hn⟩, ⟨D.ordinaryOfTrivial hn⟩⟩

end Diagonal

/-- The rank, height and marked-group conclusions of Theorem C used here. -/
theorem realization :
  ∀ (M : Model) (Γ : Type) [Group Γ] [Finite Γ] (c : Γ), c ^ 2 = 1 → (∀ g, Commute c g) →
    ∃ E : Model, E.rank = Nat.card Γ * M.rank ∧
      E.height = min M.height (twoHeight (Abelianization.of c)) ∧
      ∃ e : E.marked ≃* M.marked × Γ, e E.z = (M.z,c) := by
  intro M Γ g f c hc cent
  exact ⟨Model.mk (diagonal M.C Γ c hc cent), theorem_C M.C Γ c hc cent⟩

end CatLib.PivotalHeight
