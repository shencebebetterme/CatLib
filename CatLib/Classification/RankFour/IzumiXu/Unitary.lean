/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:23:17 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Recognition
public import CatLib.Models.IzumiXu.Galois.Unitary

/-! # Unitary recognition for both C₃ near-group rows of multiplicity three and six -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Classification
open CategoryTheory TensorCategory GradedHilbert FusionTable
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
universe u v

variable (s : Branch)

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = (row s).table)

include h in
/-- Both phases with positive exceptional loop have unitary models, with no extra assumptions on the input category. -/
theorem pseudoUnitary_iff :
    IsPseudoUnitary C ↔ ∃! b, IsTensorEquivalent ℂ (Galois.unitaryRealization s b).C C := by
  obtain ⟨σ,r⟩ := recognize s e h
  exact r.pseudoUnitary_iff.trans <| (Galois.pseudoUnitary_iff s σ).trans <|
    (Galois.fixed_loop_iff s σ).trans (UnitaryRealization.models_congr _ r.symm)

include h in
theorem unitaryModel_iff : Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C :=
  UnitaryRealization.unitary_iff (Galois.unitaryRealization s) id (pseudoUnitary_iff s e h)

end

theorem unitary_of_pseudoUnitary (P : Realization ℂ (row s).table_laws) :
    IsPseudoUnitary P.C → Nonempty (UnitaryModel P.C) :=
  (unitaryModel_iff s P.labels P.table_eq).mpr

theorem recognize_unitary {C : Type*} [Category* C] [UFC C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = (row s).table) :
    ∃! b, ∃ (F : (Galois.unitaryRealization s b).C ⥤ C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F :=
  UnitaryRealization.recognize_unitary _ (pseudoUnitary_iff s e h)

/-- Unmarked equivalence classes in arbitrary universes. -/
def unitaryClasses :
    Quotient (UnitaryRealization.tensorSetoid.{u,v} (row s).table_laws) ≃ Bool :=
  UnitaryRealization.classesOfModels (Galois.unitaryRealization s) fun P =>
    (pseudoUnitary_iff s P.labels P.table_eq).mp (CatLib.Unitary.pseudoUnitary _)

theorem unitary_card :
    UnitaryRealization.unitaryTensorCount (row s).table_laws = 2 := by
  unfold UnitaryRealization.unitaryTensorCount
  rw [Nat.card_congr (unitaryClasses s)]
  simp

end CatLib.IzumiXu.Classification
