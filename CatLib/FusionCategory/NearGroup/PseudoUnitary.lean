/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:18:12 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.VacuumInvariant
public import CatLib.FusionCategory.FusionMultiplicity.PseudoUnitary

/-! # Rigidity of the vacuum parameter on pseudo-unitary near groups -/

@[expose] public section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [AddCommGroup G] {N : Rules I M} (S : NearGroup N G)

/-- The vacuum is the inverse trace of a self-pairing on the exceptional
line. Any two pseudo-unitary solutions therefore have equal vacuum squares. -/
theorem vacuum_sq_eq (A B : N.Recoupling ℂ) [RigidCategory A.Space] [RigidCategory B.Space] :
    let := FusionCategory.ofExisting ℂ A.Space
    let := FusionCategory.ofExisting ℂ B.Space
    IsPseudoUnitary A.Space → IsPseudoUnitary B.Space → S.cross A 0 0 ^ 2 = S.cross B 0 0 ^ 2 := by
  intro _ _ h k
  obtain ⟨p,hp⟩ := S.vacuum_trace_value A
  obtain ⟨q,hq⟩ := S.vacuum_trace_value B
  have e := A.loop_sq_eq B S.star p q h k
  exact inv_injective <| (inv_pow _ _).symm.trans <|
    (congrArg (· ^ 2) hp.symm).trans <| e.trans <| (congrArg (· ^ 2) hq).trans (inv_pow _ _)

end CatLib.FusionMultiplicity.NearGroup
