/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:32:50 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Modes
public import CatLib.NumberTheory.SmallRealConductors
public import CatLib.NumberTheory.ConductorEight

/-! # The conductor-eight exception for quartic modes

Pullback along an even quotient preserves nontriviality. Distinct
quadratic modes cannot both come from the real character of conductor
eight. The faithful mode has conductor at least fifteen.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.QuarticTrace
open QuadraticCharacter
variable {G : Type*} [Group G] {N : ℕ} [NeZero N] (π : (ZMod N)ˣ →* G)
    (onto : Function.Surjective π) (even : π (-1) = 1)
    {w : Fin 4 ≃ G} {i : Fin 4} {η : G →* ℂˣ}

local notation "χ" => (MulChar.ofUnitHom (η.comp π) : DirichletCharacter ℂ N)

omit [NeZero N] in
theorem pull_val (η : G →* ℂˣ) (a : (ZMod N)ˣ) :
    MulChar.ofUnitHom (η.comp π) a = (η (π a) : ℂ) :=
  MulChar.ofUnitHom_coe _ _

omit [NeZero N] in
theorem pull_unit (η : G →* ℂˣ) (a : (ZMod N)ˣ) :
    (MulChar.ofUnitHom (η.comp π)).toUnitHom a = η (π a) :=
  Units.ext (by rw [MulChar.coe_toUnitHom,pull_val])

include even in
omit [NeZero N] in
theorem pull_even (η : G →* ℂˣ) :
    DirichletCharacter.Even (MulChar.ofUnitHom (η.comp π)) := by
  change MulChar.ofUnitHom (η.comp π) ((-1 : (ZMod N)ˣ) : ZMod N) = 1
  rw [pull_val,even,map_one,Units.val_one]

namespace PairMode
variable (mode : PairMode w i η)
include mode


omit [NeZero N] in
theorem quadratic : (χ).IsQuadratic := by
  intro a
  by_cases unit : IsUnit a
  · obtain ⟨b,rfl⟩ := unit
    obtain ⟨j,hj⟩ := w.surjective (π b)
    rw [pull_val,← hj,mode j]
    split <;> simp
  · exact Or.inl ((χ).map_nonunit unit)

include onto in
omit [NeZero N] in
theorem moves : ∃ a, (χ).toUnitHom a ≠ 1 := by
  obtain ⟨x,hx⟩ := mode.nontrivial
  obtain ⟨a,ha⟩ := onto x
  exact ⟨a,by rw [pull_unit,ha]; exact hx⟩

include onto even

theorem five : 5 ≤ DirichletCharacter.conductor (χ) :=
  five_le_even_conductor (χ) (pull_even π even η) (mode.moves π onto)

omit [NeZero N] in
theorem not_both_eight {k : Fin 4} {θ : G →* ℂˣ} (other : PairMode w k θ)
    (ni : i ≠ 0) (ne : i ≠ k) (eight : DirichletCharacter.conductor (χ) = 8) :
    DirichletCharacter.conductor (MulChar.ofUnitHom (θ.comp π)) ≠ 8 := by
  intro both
  have d : 8 ∣ N := eight ▸ DirichletCharacter.conductor_dvd_level (χ)
  obtain ⟨a,ha⟩ := onto (w i)
  have h := kernel_eight (χ) (pull_even π even η) eight d (mode.moves π onto) a
  have h' := kernel_eight _ (pull_even π even θ) both d (other.moves π onto) a
  have bad := h'.mpr (h.mp (by rw [pull_unit,ha]; apply Units.ext; simp [mode i]))
  rw [pull_unit,ha] at bad
  have v := other i
  rw [bad,Units.val_one] at v
  norm_num [ni,ne] at v

end PairMode


include onto even in
theorem fifteen [Fintype G] (w : Fin 4 ≃ G) (faithful : ∃ x, (η x)^2 ≠ 1) :
    15 ≤ DirichletCharacter.conductor (χ) := by
  have size : Fintype.card G = 4 := by rw [← Fintype.card_congr w,Fintype.card_fin]
  apply fifteen_le_even_quartic_conductor (χ) (pull_even π even η)
  · intro a
    rw [pull_unit,← map_pow,← size,pow_card_eq_one,map_one]
  · obtain ⟨x,hx⟩ := faithful
    obtain ⟨a,ha⟩ := onto x
    exact ⟨a,by rw [pull_unit,ha]; exact hx⟩

omit [NeZero N] in
theorem inverse_conductor (η : G →* ℂˣ) :
    DirichletCharacter.conductor (MulChar.ofUnitHom ((η.comp π)⁻¹)) =
      DirichletCharacter.conductor (MulChar.ofUnitHom (η.comp π)) := by
  change DirichletCharacter.conductor (MulChar.mulEquivToUnitHom.symm ((η.comp π)⁻¹)) = _
  rw [map_inv,DirichletCharacter.conductor_inv]
  rfl

end CatLib.RankFive.QuarticTrace
