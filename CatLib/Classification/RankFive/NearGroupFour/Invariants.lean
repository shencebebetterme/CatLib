/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:57:06 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Reduction
public import CatLib.FusionCategory.NearGroup.VacuumInvariant
import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Completeness of the vacuum and cyclic mixed phase for rigid symbols -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory FusionMultiplicity NearGroup TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 4096

private theorem generator (f : Lines .cyclic ≃+ Lines .cyclic) :
    f 1 = 1 ∨ f 1 = -1 := by
  have nz : f 1 + f 1 ≠ 0 := by
    rw [← map_add]
    exact (map_ne_zero_iff f f.injective).mpr (by decide)
  exact (by decide : ∀ i : Fin 4, i+i ≠ 0 → i = 1 ∨ i = -1) _ nz

private theorem orientation (R : Solution .cyclic) (f : Lines .cyclic ≃+ Lines .cyclic) :
    (shape .cyclic).gXg R (f 1) (f 1) = (shape .cyclic).gXg R 1 1 := by
  rcases generator f with e|e
  · rw [e]
  let S := shape .cyclic
  have h := S.normalized_normal R
  rw [e,← S.normalized_gXg R]
  apply mul_left_cancel₀ (S.gXg_ne (S.normalized R) (-1) 1)
  rw [← h.gXg_add',← h.gXg_add,add_neg_cancel,neg_add_cancel,S.gXg_zero,S.gXg_zero']

variable {s : Shape} (R Q : Solution s) [RigidCategory R.Space] [RigidCategory Q.Space]

/-- This criterion concerns unmarked equivalence. In the cyclic case changing
the choice of generator does not change the mixed coefficient. -/
theorem equivalent_iff :
    IsTensorEquivalent ℂ R.Space Q.Space ↔ invariant s R = invariant s Q := by
  refine ⟨fun t => ?_,equivalent_of_invariant⟩
  obtain ⟨E,m,_,l⟩ := (isTensorEquivalent_iff ..).mp t
  refine Prod.ext ((shape s).vacuum_equiv (shape s) E) ?_
  cases s
  · rfl
  · obtain ⟨f,h⟩ := (shape .cyclic).bicharacter_equiv (shape .cyclic) E
    exact (h 1 1).trans (orientation Q f)

end CatLib.NearGroupFour
