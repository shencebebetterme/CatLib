/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:02:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Gauge
public import CatLib.HopfAlgebra.QuasiRep.Dual
public import CatLib.TensorCategory.Reconstruction.Quasi.Invariance
public import CatLib.TensorCategory.Reconstruction.Quasi.Recovery

/-! # Recovering one normalized twist from an equivalence of representations

Use EGNO 5.12.7 and uniqueness of a quasi-fiber functor. The argument does
not require semisimplicity or algebraic closure. This is the reconstruction
step of quantum-topology R221 (4934c65) in the target-twist convention.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasiBialgebra
open CategoryTheory FiniteModuleRep
set_option backward.isDefEq.respectTransparency false

variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    [FiniteDimensional k A] [FiniteDimensional k B] (Q : QuasiBialgebra k A)
    (R : QuasiBialgebra k B)

/-- For finite quasi-bialgebras the converse to restriction of scalars holds
with a single change of coordinates and a single normalized twist. -/
theorem gauge_iff_quasiFiberEquivalent :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    Nonempty (Q.GaugeEquiv R) ↔ QuasiFiberEquivalent k (forget k A) (forget k B) := by
  let := Q.monoidalCategory
  let := R.monoidalCategory
  let := finiteAbelianOfLarge k A
  let := finiteAbelianOfLarge k B
  refine ⟨fun ⟨E⟩ => E.quasiFiberEquivalent.symm,fun h => ?_⟩
  obtain ⟨E⟩ := FiberEnd.gaugeEquiv_of_quasiFiberEquivalent
    R.quasiFiberStructure Q.quasiFiberStructure
    R.quasiFiberStructure_isNormalized Q.quasiFiberStructure_isNormalized h.symm
  exact ⟨(Q.recoverStrict.transGauge E).transStrict R.recoverStrict.symm⟩

/-- For quasi-Hopf algebras the extra condition comparing forgetful
functors follows from rigidity. In fact only the source needs an antipode. -/
theorem gauge_iff_tensorEquivalent (hQ : Q.IsQuasiHopf) :
    letI := Q.monoidalCategory
    letI := R.monoidalCategory
    Nonempty (Q.GaugeEquiv R) ↔ ∃ E : FiniteModuleRep k A ≌ FiniteModuleRep k B,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let := Q.monoidalCategory
  let := R.monoidalCategory
  let := finiteAbelianOfLarge k A
  let := finiteAbelianOfLarge k B
  let := Q.monoidalPreadditive
  let := Q.ringCategory
  let := hQ.choose.rightRigidCategory
  rw [Q.gauge_iff_quasiFiberEquivalent R]
  constructor
  · rintro ⟨E,l,m,-⟩
    exact ⟨E,l,m⟩
  · rintro ⟨E,l,⟨m⟩⟩
    exact ⟨E,l,⟨m⟩,Q.quasiFiberStructure.nonempty_iso (R.quasiFiberStructure.precomp E)⟩

end CatLib.QuasiBialgebra
