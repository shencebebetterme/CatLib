/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Realization

/-! # Theorem 5.7, the possible rank multipliers -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory BalancedCover
set_option backward.isDefEq.respectTransparency false

/-- The marked and ordinary realization problem with a specified rank multiplier. -/
def UniversalRank (d : ℕ) : Prop :=
  ∀ (Γ : Type) [Group Γ] [Finite Γ] (c : Γ), c ^ 2 = 1 → ∀ cent : ∀ g, Commute c g,
    letI : (Subgroup.zpowers c).Normal := Subgroup.normal_of_le_center
      (Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun g => (cent g).symm))
    ∃ M : Model, M.rank = d * Nat.card Γ ∧ (∃ e : M.marked ≃* Γ, e M.z = c) ∧
      Nonempty (M.group ≃* Γ ⧸ Subgroup.zpowers c)

/-- A rank works exactly when it supports a nonpivotal category with trivial grading. -/
theorem theorem_5_7_rank (d : ℕ) : UniversalRank d ↔
    ∃ M : Model, M.rank = d ∧ M.height = ⊤ ∧ Subsingleton M.group := by
  constructor
  · intro all
    obtain ⟨M,rank,⟨e,_⟩,_⟩ := all Unit 1 (one_pow _) (fun _ => Commute.one_left _)
    let : Subsingleton (markedGroup M.C) := e.injective.subsingleton
    refine ⟨M,by simpa using rank,?_, (forgetDegree_surjective M.C).subsingleton⟩
    rw [Model.height,pivotalHeight_eq_top_iff]
    change ¬ AdmitsPivotalStructure M.C
    rw [pivotal_iff_signDegree,not_not]
    have h : M.z = 1 := e.injective (Subsingleton.elim _ _)
    change M.z ∈ commutator M.marked
    rw [h]
    exact Subgroup.one_mem _
  · rintro ⟨M,rank,top,triv⟩ Γ g fin c hc cent
    let h : Subsingleton (semisimpleUniversalGradingGroup ℂ M.C) := triv
    have hn := (pivotalHeight_eq_top_iff M.C).mp top
    refine ⟨Model.mk (diagonal M.C Γ c hc cent), ?_, theorem_C_trivial M.C Γ c hc cent hn⟩
    rw [← rank,mul_comm]
    exact (theorem_C M.C Γ c hc cent).1

end CatLib.PivotalHeight
