/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:11:37 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.ScalarAction
public import CatLib.Classification.RankFive.Izumi.UnitaryForms
public import CatLib.Classification.RankFour.IzumiXu.ComplexConjugate

/-! # Complex conjugation on the rank-five Izumi tensor forms -/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory FusionMultiplicity FusionTable TensorCategory IzumiXu
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Laws" => RankFive.table_laws Model.izumiEquivariantization
local notation "X" => IzumiXu.Reflection.realization

private theorem positive (b : Bool × Bool) :
    IsPseudoUnitary ((X).conjugate (Galois.automorphism .six b)).C ↔ b.2 = false :=
  (unitaryModel_iff ((X).conjugate (Galois.automorphism .six b)).table_eq).symm.trans
    (chosen_unitary_iff (X) Reflection.unitaryModel.pseudoUnitary b)

variable (P : Realization ℂ Laws) (Q : Realization ℂ Laws)

/-- No rank-five Izumi tensor class is fixed by complex conjugation. -/
theorem no_real_class : ¬ IsTensorEquivalent ℂ (P.conjugate starRingAut).C P.C :=
  Galois.no_fixed_phase .six (X) conjugate_iff (exists_unique P.table_eq).choose_spec.1

theorem same_dimension_iff :
    TensorCategory.globalDim ℂ P.C = TensorCategory.globalDim ℂ Q.C ↔
      ∃! a, IsTensorEquivalent ℂ (P.conjugate (Hilbert.conjugation a)).C Q.C :=
  Galois.dimension_pair_iff .six (X) conjugate_iff (exists_unique P.table_eq).choose_spec.1
    (exists_unique Q.table_eq).choose_spec.1 positive

theorem same_sign_iff :
    (IsPseudoUnitary P.C ↔ IsPseudoUnitary Q.C) ↔
      ∃! a, IsTensorEquivalent ℂ (P.conjugate (Hilbert.conjugation a)).C Q.C :=
  Galois.phase_pair_iff .six (X) conjugate_iff (exists_unique P.table_eq).choose_spec.1
    (exists_unique Q.table_eq).choose_spec.1 positive

end CatLib.RankFive.Izumi
