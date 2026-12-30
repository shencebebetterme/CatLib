/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:22:26 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Unitary

/-! # Unitary recognition for all order-four near-group realizations -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour
open CategoryTheory TensorCategory GradedHilbert FusionTable
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 950000
universe u v

variable (s : Shape)

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = RankFive.table (row s))

include h in
/-- The pseudo-unitary classes are the positive vacuum classes, with
either phase in the cyclic case. -/
theorem pseudoUnitary_iff :
    IsPseudoUnitary C ↔ ∃! b, IsTensorEquivalent ℂ (Galois.orientedRealization s b).C C := by
  obtain ⟨b,r,_⟩ := exists_unique s e h
  let σ := automorphism s b
  exact r.pseudoUnitary_iff.symm.trans <| (Galois.pseudoUnitary_iff s σ).trans <|
    (Galois.fixed_vacuum_iff s σ).trans (UnitaryRealization.models_congr _ r)

include h in
theorem unitaryModel_iff : Nonempty (UnitaryModel C) ↔ IsPseudoUnitary C :=
  UnitaryRealization.unitary_iff (Galois.orientedRealization s) id (pseudoUnitary_iff s e h)

end

theorem unitary_of_pseudoUnitary (P : Realization ℂ (RankFive.table_laws (row s))) :
    IsPseudoUnitary P.C → Nonempty (UnitaryModel P.C) :=
  (unitaryModel_iff s P.labels P.table_eq).mpr

theorem recognize_unitary {C : Type*} [Category* C] [UFC C]
    (e : Label ≃ SimpleClass C) (h : categoryTable ℂ e = RankFive.table (row s)) :
    ∃! b, ∃ (F : (Galois.orientedRealization s b).C ⥤ C) (_ : F.Monoidal),
      IsUnitaryMonoidalEquivalence F :=
  UnitaryRealization.recognize_unitary _ (pseudoUnitary_iff s e h)

/-- Unmarked equivalence classes in arbitrary universes. -/
def unitaryClasses :
    Quotient (UnitaryRealization.tensorSetoid.{u,v} (RankFive.table_laws (row s))) ≃
      UnitaryMarks s :=
  UnitaryRealization.classesOfModels (Galois.orientedRealization s) fun P =>
    (pseudoUnitary_iff s P.labels P.table_eq).mp (CatLib.Unitary.pseudoUnitary _)

theorem unitary_card :
    UnitaryRealization.unitaryTensorCount (RankFive.table_laws (row s)) =
      if s = .klein then 1 else 2 := by
  unfold UnitaryRealization.unitaryTensorCount
  rw [Nat.card_congr (unitaryClasses s)]
  cases s <;> simp [UnitaryMarks]

end CatLib.NearGroupFour
