/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:33:18 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CentralizerFormula
public import CatLib.FusionCategory.Grading.MaximalSymmetric

/-! # The diagonal generators in EGNO 9.14.14

Let L = K′. The generators are the two lifts of L′ = K ∨ C′ and the
diagonals X⁺ ⊗ X⁻ for simple X in L. The assumption on the adjoint of L
forces scalar monodromy. The two lifts have reciprocal scalars, which
cancel on the diagonal (EGNO (9.24)).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
local notation "P" => Center.ofBraided C
local notation "R" => reverseBraided (A := C)

/-- The two copies of L′ and the diagonal simple labels of L. -/
inductive DiagonalGenerator (L : ClosedSimpleClasses k C) : Center C → Prop
  | positive (X : C) (hx : L.centralizer.property X) : DiagonalGenerator L ((P).obj X)
  | negative (X : C) (hx : L.centralizer.property X) : DiagonalGenerator L ((R).obj X)
  | diagonal (X : C) (s : Simple X) (hx : L.property X) :
      DiagonalGenerator L ((P).obj X ⊗ (R).obj X)

omit [IsAlgClosed k] in
theorem centralizes_positive_negative (X Y : C) :
    Centralizes ((P).obj X) ((R).obj Y) :=
  (centralizes_negative_iff _ _).mpr rfl

omit [IsAlgClosed k] in
theorem centralizes_positive_positive {X Y : C} (h : Centralizes X Y) :
    Centralizes ((P).obj X) ((P).obj Y) :=
  (centralizes_positive_iff _ _).mpr ((centralizes_iff_braiding ..).mp h)

omit [IsAlgClosed k] in
theorem centralizes_negative_negative (X Y : C) :
    Centralizes ((R).obj X) ((R).obj Y) ↔ Centralizes X Y := by
  rw [centralizes_negative_iff, centralizes_iff_braiding]
  exact eq_comm

variable [CharZero k]
local instance centerDiagonalGenerators : BraidedFusionCategory k (Center C) := BraidedFusionCategory.ofExisting k _

omit [IsAlgClosed k] [CharZero k] in
/-- The negative lift inverts the monodromy scalar. -/
theorem scalarMonodromy_negative {X Y : C} {r : kˣ} (h : ScalarMonodromy r X Y) :
    ScalarMonodromy r⁻¹ ((R).obj X) ((R).obj Y) := by
  apply Center.ext
  change (β_ Y X).inv ≫ (β_ X Y).inv = ((r⁻¹ : kˣ) : k) • 𝟙 (X ⊗ Y)
  apply (cancel_epi (β_ Y X).hom).mp
  rw [Iso.hom_inv_id_assoc, Linear.comp_smul, Category.comp_id,
    ScalarMonodromy.iff_braiding.mp h.symm, smul_smul]
  simp

omit [IsAlgClosed k] [CharZero k] in
/-- Equation (9.24) on the diagonal, with no choice of grading needed. -/
theorem centralizes_diagonal_of_scalar {X Y : C} (h : HasScalarDoubleBraiding k X Y) :
    Centralizes ((P).obj X ⊗ (R).obj X) ((P).obj Y ⊗ (R).obj Y) := by
  obtain ⟨r, hr⟩ := h
  have a : ScalarMonodromy r ((P).obj X) ((P).obj Y) := by
    apply Center.ext
    exact hr
  have b : ScalarMonodromy (1 : kˣ) ((P).obj X) ((R).obj Y) :=
    ScalarMonodromy.one_iff.mpr (centralizes_positive_negative X Y)
  have c : ScalarMonodromy (1 : kˣ) ((R).obj X) ((P).obj Y) :=
    ScalarMonodromy.one_iff.mpr (centralizes_positive_negative Y X).symm
  have d := scalarMonodromy_negative (X := X) (Y := Y) (r := r) hr
  apply (ScalarMonodromy.one_iff (k := k)).mp
  simpa using (a.tensor_right b).tensor_left (c.tensor_right d)

variable (L : ClosedSimpleClasses k C)

omit [CharZero k] in
/-- The criterion on the adjoint says that L projectively centralizes itself. -/
theorem scalarMonodromy_of_adjoint_le_centralizer (adj : L.adjoint ≤ L.centralizer)
    {X Y : C} [Simple X] [Simple Y] (hx : L.property X) (hy : L.property Y) :
    HasScalarDoubleBraiding k X Y := by
  have prod : L.adjoint.property (Y ⊗ (Yᘁ : C)) := by
    rw [L.property_adjoint]
    exact fun _ _ _ gen => gen _ ⟨Y,hy,inferInstance,⟨Iso.refl _⟩⟩
  have h := (ClosedSimpleClasses.property_le_iff ..).mpr adj _ prod
  rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at h
  exact (hasScalarDoubleBraiding_iff_centralizes_tensor_dual X Y).mpr (h X hx).symm

omit [CharZero k] in
/-- The generating objects centralize one another. -/
theorem DiagonalGenerator.centralizes (sym : L.centralizer ≤ L) (adj : L.adjoint ≤ L.centralizer)
    {X Y : Center C} (x : DiagonalGenerator L X) (y : DiagonalGenerator L Y) : Centralizes X Y := by
  have h {A B : C} (a : L.centralizer.property A) (b : L.property B) : Centralizes A B := by
    rw [ClosedSimpleClasses.centralizer, centralizerClasses_property] at a
    exact a B b
  have le := (ClosedSimpleClasses.property_le_iff ..).mpr sym
  cases x <;> cases y
  · exact centralizes_positive_positive (h ‹_› (le _ ‹_›))
  · exact centralizes_positive_negative _ _
  · exact ((centralizes_positive_positive (h ‹_› ‹_›)).symm.tensor_left
      (centralizes_positive_negative _ _).symm).symm
  · exact (centralizes_positive_negative _ _).symm
  · exact (centralizes_negative_negative ..).mpr (h ‹_› (le _ ‹_›))
  · exact ((centralizes_positive_negative _ _).tensor_left
      ((centralizes_negative_negative ..).mpr (h ‹_› ‹_›)).symm).symm
  · exact (centralizes_positive_positive (h ‹_› ‹_›)).symm.tensor_left
      (centralizes_positive_negative _ _).symm
  · exact (centralizes_positive_negative _ _).tensor_left
      ((centralizes_negative_negative ..).mpr (h ‹_› ‹_›)).symm
  · exact centralizes_diagonal_of_scalar (scalarMonodromy_of_adjoint_le_centralizer L adj ‹_› ‹_›)

end CatLib.FusionCenter
