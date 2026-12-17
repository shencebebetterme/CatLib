/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:02:56 +08:00
-/
module

public import CatLib.LieTheory.CompleteReducibility
public import CatLib.LieTheory.SolvableSeries

/-! # Reductive Lie algebras in characteristic zero -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable (K L : Type*) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [HasCentralRadical K L]

/-- The quotient by the center and hence the image of the adjoint
representation of a reductive Lie algebra is semisimple. -/
theorem semisimple_ad_range : IsSemisimple K (ad K L).range := by
  have ker : (ad K L).ker = radical K L := by simp
  have : HasTrivialRadical K (L ⧸ (ad K L).ker) := by
    rw [ker]
    exact quotient_radical_hasTrivialRadical
  have := (ad K L).quotKerEquivRange.isKilling
  infer_instance

/-- Kirillov 6.24. The center of a finite-dimensional reductive Lie
algebra has a complementary semisimple ideal. Apply Weyl's theorem to
the action of the *image* of the adjoint representation on the original
space, then identify the invariant complement with the central quotient. -/
theorem exists_semisimple_complement_center :
    ∃ J : LieIdeal K L, IsCompl (center K L) J ∧ IsSemisimple K J := by
  let A := (ad K L).range
  have : IsSemisimple K A := semisimple_ad_range K L
  let : LieRingModule A L := LieRingModule.compLieHom L A.incl
  let : LieModule K A L := LieModule.compLieHom L A.incl
  let Z : LieSubmodule K A L :=
    { toSubmodule := (center K L).toSubmodule
      lie_mem := by
        intro a x hx
        obtain ⟨y, hy⟩ := a.property
        change a.val x ∈ center K L
        rw [← hy]
        exact (center K L).lie_mem hx }
  have := weyl_complete_reducibility K A L
  obtain ⟨U, hU⟩ := exists_isCompl Z
  let J : LieIdeal K L :=
    { toSubmodule := U.toSubmodule
      lie_mem := by
        intro x y hy
        let a : A := ⟨ad K L x, x, rfl⟩
        exact U.lie_mem (x := a) hy }
  have hsub := LieSubmodule.isCompl_toSubmodule.mpr hU
  have h : IsCompl (center K L) J := LieSubmodule.isCompl_toSubmodule.mp hsub
  refine ⟨J, h, ?_⟩
  have : HasTrivialRadical K (L ⧸ center K L) := by
    rw [← radical_eq_center]
    exact quotient_radical_hasTrivialRadical
  have := (complementEquivQuotient (center K L) J h).symm.isKilling
  infer_instance

end CatLib.LieTheory
