/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:21:16 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.TransportAntipode
public import CatLib.HopfAlgebra.QuasiRep.FiniteAntipode
public import CatLib.TensorCategory.Reconstruction.Quasi.Antipode

/-! # The rigidity criterion for finite quasi-bialgebras

Schauenburg, *Two characterizations of finite quasi-Hopf algebras*,
Theorem 3.1, conditions (1) and (2). Reconstruct a quasi-antipode on the
endomorphisms of the forgetful functor and transport it to the original
algebra. It is enough to assume the existence of one side of duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory FiniteModuleRep FiberEnd
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H] [Algebra k H] [FiniteDimensional k H]
  (Q : QuasiBialgebra k H)

/-- Right duals in the module category produce a triple `(S, α, β)` on
`H` itself via the regular action `H ≃ₐ[k] End (forget k H)`. -/
def quasiAntipodeOfRightRigid :
    letI := Q.monoidalCategory
    RightRigidCategory (FiniteModuleRep k H) → QuasiAntipode Q := by
  letI := Q.monoidalCategory
  intro d
  letI := Q.monoidalPreadditive
  letI := Q.ringCategory
  letI := finiteAbelianOfLarge k H
  let s := reconstructedQuasiAntipode k (forget k H) Q.quasiFiberStructure
    Q.quasiFiberStructure_isNormalized
  exact s.pullback (endAlgEquivOfLarge k H) Q.recover_counit Q.recover_delta Q.recover_associator

/-- A finite quasi-bialgebra has a bijective quasi-antipode exactly when
its finite modules have right duals in Mathlib's convention. -/
theorem isQuasiHopf_iff_rightRigid :
    letI := Q.monoidalCategory
    Q.IsQuasiHopf ↔ Nonempty (RightRigidCategory (FiniteModuleRep k H)) := by
  let := Q.monoidalCategory
  exact ⟨fun ⟨s, _⟩ => ⟨s.rightRigidCategory⟩,
    fun ⟨d⟩ => (Q.quasiAntipodeOfRightRigid d).isQuasiHopf⟩

/-- Schauenburg 3.1 (1) ↔ (2), with rigidity on the given representation
category and the associator defined by `Q.associator`. -/
theorem isQuasiHopf_iff_rigid :
    letI := Q.monoidalCategory
    Q.IsQuasiHopf ↔ Nonempty (RigidCategory (FiniteModuleRep k H)) := by
  let := Q.monoidalCategory
  exact ⟨fun ⟨s, hs⟩ => ⟨s.rigidCategory hs⟩,
    fun ⟨d⟩ => Q.isQuasiHopf_iff_rightRigid.mpr ⟨d.toRightRigidCategory⟩⟩

end CatLib.QuasiBialgebra
