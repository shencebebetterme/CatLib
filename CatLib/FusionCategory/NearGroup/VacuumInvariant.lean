/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:51:52 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Invariants
public import CatLib.FusionCategory.FusionMultiplicity.VacuumTrace
public import CatLib.FusionCategory.FusionMultiplicity.VacuumCriterion

/-! # The near-group vacuum is invariant under tensor equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I J M L G H k : Type} [Field k] [IsAlgClosed k] [AddCommGroup G] [AddCommGroup H]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]
    {N : Rules I M} {P : Rules J L} (S : NearGroup N G) (T : NearGroup P H)

omit [Fintype I] [Fintype M] in
theorem self_vacuum (i : M) : N.allows S.star S.star N.unit i = decide (i = N.unitSlot) := by
  apply Bool.eq_iff_iff.mpr
  rw [← S.zero,S.xxg,decide_eq_true_iff]

omit [IsAlgClosed k] in
theorem vacuum_trace_value (A : N.Recoupling k) [RigidCategory A.Space] :
    let := FusionCategory.ofExisting k A.Space
    ∃ p : ExactPairing (A.simpleLine S.star) (A.simpleLine S.star),
      pairingTrace k p p = (S.cross A 0 0)⁻¹ := by
  let := FusionCategory.ofExisting k A.Space
  obtain ⟨nz,eq⟩ := A.vacuum_of_rigid (by simp [S.self_vacuum]) S.self_vacuum
  refine ⟨A.exactPairingOfVacuum _ _ S.self_vacuum nz.ne_zero eq,?_⟩
  apply (pairingTrace_eq_iff _ _ _ _).mpr
  rw [cross,S.zero]
  exact A.vacuum_loop _ S.self_vacuum nz.ne_zero eq

theorem vacuum_equiv {A : N.Recoupling k} {B : P.Recoupling k}
    [RigidCategory A.Space] [RigidCategory B.Space]
    (E : A.Space ≌ B.Space) [E.functor.Monoidal] [E.functor.Linear k] :
    S.cross A 0 0 = T.cross B 0 0 := by
  let := FusionCategory.ofExisting k A.Space
  let := FusionCategory.ofExisting k B.Space
  obtain ⟨p,hp⟩ := S.vacuum_trace_value A
  obtain ⟨q,hq⟩ := T.vacuum_trace_value B
  exact inv_injective (hp.symm.trans ((S.star_trace T E p q).trans hq))

end CatLib.FusionMultiplicity.NearGroup
