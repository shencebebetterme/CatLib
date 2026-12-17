/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:03:15 +08:00
-/
module

public import CatLib.TensorCategory.IntegralFiber.Basic
public import CatLib.TensorCategory.Reconstruction.Quasi.HopfClassification

/-! # Integral finite tensor categories as representations (EGNO 6.1.14) -/

@[expose] public section
noncomputable section
namespace CatLib.SimpleProjectiveCovers

open CategoryTheory FiberEnd
set_option backward.isDefEq.respectTransparency false

universe w u v
variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{w} C]
    [FiniteTensorCategory k C] (P : SimpleProjectiveCovers C)

/-- Pull back the forgetful functor. This implication works with a quasi-bialgebra
whose representation category happens to be equivalent to C. -/
theorem isIntegral_of_representation {H : Type v} [Ring H] [Algebra k H]
    (Q : QuasiBialgebra k H) (e : C ≌ FiniteModuleRep k H) [e.functor.Linear k]
    (m : letI := Q.monoidalCategory; e.functor.Monoidal) : P.IsIntegral k := by
  let := Q.monoidalCategory
  let := m
  exact (P.isIntegral_iff_exists_quasiFiber k).mpr
    ⟨e.functor ⋙ FiniteModuleRep.forget k H, ⟨Q.quasiFiberStructure.precomp e⟩⟩

/-- EGNO 6.1.14. The tensor equivalence need not preserve any prescribed functor
to vector spaces. The forward construction uses the actual endomorphism algebra
of the functor represented by the integral regular object. -/
theorem isIntegral_iff_quasiHopf :
    P.IsIntegral k ↔
      ∃ (H : Type (max u w)) (_ : Ring H) (_ : Algebra k H) (_ : FiniteDimensional k H)
        (Q : QuasiBialgebra k H), Q.IsQuasiHopf ∧
          ∃ e : C ≌ FiniteModuleRep k H, e.functor.Linear k ∧
            (letI := Q.monoidalCategory; Nonempty e.functor.Monoidal) := by
  constructor
  · intro h
    obtain ⟨F, ⟨J⟩⟩ := P.exists_quasiFiber k h
    let Q := quasiBialgebra k F J.normalized J.normalized_isNormalized
    let := Q.monoidalCategory
    obtain ⟨e, l, m, _⟩ := quasiReconstruction_of_quasiFiber k F J
    exact ⟨End F, inferInstance, inferInstance, quasiEnd_finiteDimensional k F J,
      Q, isQuasiHopf k F J.normalized J.normalized_isNormalized, e, l, m⟩
  · rintro ⟨H, r, a, d, Q, _, e, l, ⟨m⟩⟩
    exact P.isIntegral_of_representation k Q e m

end CatLib.SimpleProjectiveCovers
