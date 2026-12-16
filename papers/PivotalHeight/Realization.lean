module

public import papers.PivotalHeight.Simultaneous
public import CatLib.FusionCategory.Sphericalization.Diagonal

/-! # Theorems B and C, realization by diagonal condensation -/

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

theorem realization : Realization := by
  intro M Γ g f c hc cent
  exact ⟨Model.mk (diagonal M.C Γ c hc cent), theorem_C M.C Γ c hc cent⟩

/-- Theorem B, simultaneous realization at one rank and with one ordinary group. -/
theorem theorem_B_simultaneous (S : Finset ℕ∞) :
    ∃ (n : ℕ) (H : Type) (_ : Group H) (_ : Finite H),
      ∀ r ∈ S, ∃ E : Model, E.height = r ∧ E.rank = n ∧ Nonempty (E.group ≃* H) :=
  simultaneous realization S

/-- Theorem B, infinitely many inequivalent categories at every height. -/
theorem theorem_B_infinitely_many (r : ℕ∞) :
    ∃ E : ℕ → Model, (∀ i, (E i).height = r) ∧
      Pairwise (fun i j => ¬ Nonempty ((E i).C ≌ (E j).C)) :=
  infinitely_many realization r

end CatLib.PivotalHeight
