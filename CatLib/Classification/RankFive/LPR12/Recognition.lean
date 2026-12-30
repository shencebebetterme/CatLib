/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:05:03 +08:00
-/
module

public import CatLib.Classification.RankFive.LPR12.Invariant
public import CatLib.FusionCategory.FSymbol.Five.BinaryPhase
public import CatLib.Models.RankFive.LPR12

/-!
# Recognition by the associator phase

Every equivalence fixes labels 1 and 4 and may exchange the dual pair.
The phase is the same at either member of the pair. Conversely, a phase
match gives a tensor equivalence respecting the prescribed numbering.
No restriction on the universes of either category is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.LPR12
open CategoryTheory MonoidalCategory FSymbol.Five
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

theorem free : ∀ a b c, table .lpr12 a b c ≤ 1 := by decide +kernel

theorem permutation (p : Equiv.Perm Label)
    (m : ∀ a b c, allows (table .lpr12) a b c ↔ allows (table .lpr12) (p a) (p b) (p c)) :
    p 1 = 1 ∧ p 4 = 4 ∧ (p 2 = 2 ∨ p 2 = 3) := by
  have unit : p 0 = 0 := by
    apply (by decide +kernel :
      ∀ i, (∀ j, allows (table .lpr12) i j j) → i = 0) (p 0)
    intro j
    obtain ⟨a,rfl⟩ := p.surjective j
    exact (m 0 a a).mp ((by decide +kernel : ∀ i, allows (table .lpr12) 0 i i) a)
  have four : p 4 = 4 := by
    refine (by decide +kernel : ∀ i, i ≠ 0 → allows (table .lpr12) i i i → i = 4)
      _ ?_ ((m 4 4 4).mp (by decide +kernel))
    exact fun e => (by decide : (4 : Label) ≠ 0) (p.injective (e.trans unit.symm))
  refine ⟨?_,four,?_⟩
  · have h := (m 1 4 4).mp (by decide +kernel)
    rw [four] at h
    refine (by decide +kernel :
      ∀ i, i ≠ 0 → i ≠ 4 → allows (table .lpr12) i 4 4 → i = 1) _ ?_ ?_ h
    · exact fun e => (by decide : (1 : Label) ≠ 0) (p.injective (e.trans unit.symm))
    · exact fun e => (by decide : (1 : Label) ≠ 4) (p.injective (e.trans four.symm))
  · have h := (m 2 2 0).not.mp (by decide +kernel)
    rw [unit] at h
    exact (by decide +kernel :
      ∀ i, ¬ allows (table .lpr12) i i 0 → i = 2 ∨ i = 3) _ h

/-- Recognition of arbitrary realizations by the phase at label 2. -/
def binary : BinaryPhase (table_laws .lpr12) (-1) where
  free := free
  phase F := phase F 2
  square := phase_sq
  gauge_iff := phase_iff
  relabel P Q p g m r := by
    obtain ⟨one,four,two⟩ := permutation p m
    rw [r,phase_gauge]
    simp only [phase,one,four]
    rcases two with b|b
    · rw [b]
    · rw [b]
      exact phase_eq Q
  map F σ := (map_mul σ _ _).symm

abbrev TensorModel := FusionTable.Realization.{1,0,0} ℂ (table_laws .lpr12)
abbrev tensorRel : Setoid TensorModel := FusionTable.Realization.tensorSetoid ℂ _

theorem tensor_classification : ClassifiedBy tensorRel binary.tensorInvariant
    (fun a => a ^ 2 = -1) := binary.tensor_classification realization

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 := binary.card_tensor realization

/-- The bosonic modification and its conjugate are the two distinct categories. -/
theorem representatives :
    ¬ tensorRel.r realization (realization.conjugate starRingAut) ∧
    ∀ P : TensorModel, tensorRel.r P realization ∨
      tensorRel.r P (realization.conjugate starRingAut) :=
  ⟨binary.not_equivalent_conjugate realization,binary.equivalent_or_conjugate realization⟩

end CatLib.RankFive.LPR12
