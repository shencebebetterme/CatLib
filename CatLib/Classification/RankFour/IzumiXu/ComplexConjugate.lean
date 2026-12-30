/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:11:06 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.ScalarAction
public import CatLib.Classification.RankFour.IzumiXu.Unitary
public import CatLib.FusionCategory.Grothendieck.ComplexConjugate
import CatLib.TensorCategory.Equivalence.PseudoUnitary
import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Complex conjugation on each intrinsic dimension fiber of an Izumi–Xu family

The phase is reversed and the loop is unchanged. The two realizations
at a fixed dimension are exchanged and are never tensor equivalent.
-/

@[expose] public section
namespace CatLib.IzumiXu
open CategoryTheory FusionMultiplicity FusionTable TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (s : Branch)

namespace Galois

theorem coordinate_conjugation (a : Bool) :
    coordinate s (Hilbert.conjugation a) = (a,false) :=
  pair_injective s ((pair_coordinate s _).trans (parameter_conjugation s a))

variable {n : ℕ} {t : FusionTable n} {unit dual} {h : t.Laws unit dual}
    (P : Realization ℂ h)
    (detect : ∀ σ τ : ℂ ≃+* ℂ,
      IsTensorEquivalent ℂ (P.conjugate σ).C (P.conjugate τ).C ↔ parameter s σ = parameter s τ)
    {Q : Realization ℂ h} {R : Realization ℂ h} {b c : Bool × Bool}
    (q : IsTensorEquivalent ℂ (P.conjugate (automorphism s b)).C Q.C)
    (r : IsTensorEquivalent ℂ (P.conjugate (automorphism s c)).C R.C)
include detect q

include r in
theorem phase_shift_iff (a : Bool) :
    IsTensorEquivalent ℂ (Q.conjugate (Hilbert.conjugation a)).C R.C ↔
      a = (b.1 ^^ c.1) ∧ b.2 = c.2 := by
  rw [scalar_criterion s P detect q r,coordinate_conjugation,translate_eq_iff,translate_apply]
  simp

theorem no_fixed_phase : ¬ IsTensorEquivalent ℂ (Q.conjugate starRingAut).C Q.C := by
  intro e
  have a := ((phase_shift_iff s P detect q q true).mp e).1
  simp at a

variable (positive : ∀ a, IsPseudoUnitary (P.conjugate (automorphism s a)).C ↔ a.2 = false)
include r positive

theorem phase_pair_iff :
    (IsPseudoUnitary Q.C ↔ IsPseudoUnitary R.C) ↔
      ∃! a, IsTensorEquivalent ℂ (Q.conjugate (Hilbert.conjugation a)).C R.C := by
  rw [← q.pseudoUnitary_iff,← r.pseudoUnitary_iff,positive,positive]
  simp only [phase_shift_iff s P detect q r]
  constructor
  · intro eq
    have h : b.2 = c.2 := by simpa using eq
    exact ⟨_,⟨rfl,h⟩,fun _ u => u.1⟩
  · rintro ⟨_,⟨_,e⟩,_⟩
    rw [e]

theorem dimension_pair_iff :
    TensorCategory.globalDim ℂ Q.C = TensorCategory.globalDim ℂ R.C ↔
      ∃! a, IsTensorEquivalent ℂ (Q.conjugate (Hilbert.conjugation a)).C R.C := by
  constructor
  · intro e
    apply (phase_pair_iff s P detect q r positive).mp
    rw [Q.pseudoUnitary_iff,R.pseudoUnitary_iff,e]
  · rintro ⟨a,g,_⟩
    cases a
    · exact g.globalDim_eq
    · exact Q.globalDim_star.symm.trans g.globalDim_eq

end Galois

namespace Classification

private theorem positive (b : Bool × Bool) :
    IsPseudoUnitary ((realization s).conjugate (Galois.automorphism s b)).C ↔ b.2 = false :=
  (scalar_comparison s _).pseudoUnitary_iff.trans
    ((Galois.unitaryModel_iff s _).symm.trans (Galois.chosen_unitary_iff s b))

variable (P : Realization ℂ (row s).table_laws) (Q : Realization ℂ (row s).table_laws)

private theorem chosen :
    IsTensorEquivalent ℂ ((realization s).conjugate
      (Galois.automorphism s (exists_unique s P.labels P.table_eq).choose)).C P.C :=
  (scalar_comparison s _).trans (exists_unique s P.labels P.table_eq).choose_spec.1

theorem no_real_class : ¬ IsTensorEquivalent ℂ (P.conjugate starRingAut).C P.C :=
  Galois.no_fixed_phase s _ (conjugate_iff s) (chosen s P)

theorem same_dimension_iff :
    TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C ↔
      ∃! a, IsTensorEquivalent ℂ (P.conjugate (Hilbert.conjugation a)).C Q.C :=
  Galois.dimension_pair_iff s _ (conjugate_iff s) (chosen s P) (chosen s Q) (positive s)

theorem same_sign_iff :
    (IsPseudoUnitary P.C ↔ IsPseudoUnitary Q.C) ↔
      ∃! a, IsTensorEquivalent ℂ (P.conjugate (Hilbert.conjugation a)).C Q.C :=
  Galois.phase_pair_iff s _ (conjugate_iff s) (chosen s P) (chosen s Q) (positive s)

end Classification
end CatLib.IzumiXu
