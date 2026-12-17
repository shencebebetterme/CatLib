/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.UniversalRank
public import papers.P20261216_Shen_PivotalHeight.Impl.Seed

/-! # Theorem 5.7, universality -/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory

/-- A single positive multiplier realizes every finite group with a prescribed
central element of square one. The proof uses the symplectic example. -/
theorem universality : ∃ d : ℕ, 0 < d ∧ UniversalRank d := by
  obtain ⟨M,top,triv⟩ := seed
  let : Nonempty (SimpleClass M.C) := ⟨fusionUnitClass ℂ⟩
  exact ⟨M.rank, Nat.card_pos, (theorem_5_7_rank _).mpr ⟨M,rfl,top,triv⟩⟩

/-- Theorem 5.7. In the forward direction the witness can be chosen
independently of the given counterexample. -/
theorem theorem_5_7 :
    (∃ M : Model, ¬ AdmitsPivotalStructure M.C) ↔ ∃ d : ℕ, 0 < d ∧ UniversalRank d := by
  refine ⟨fun _ => universality, ?_⟩
  rintro ⟨d,_,hd⟩
  obtain ⟨M,_,top,_⟩ := (theorem_5_7_rank d).mp hd
  exact ⟨M, (pivotalHeight_eq_top_iff M.C).mp top⟩

end CatLib.PivotalHeight
