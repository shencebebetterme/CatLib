/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:13:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidedFieldEntries
public import CatLib.FusionCategory.Frobenius.BraidedFieldWords

/-! # One number field for every braid action in Corollary 4.5

First descend the tensor data, then enlarge the number field with the
finitely many algebraic crossing matrices. This works simultaneously for
every word and every source object of a complex braided fusion category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory Limits MonoidalCategory Semisimple AlgebraicFrame Filter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- Every algebraic system of tensor coordinates over `k` also has
algebraic crossings in the *same* frames. -/
theorem eventually_braided_coordinates (P : AlgebraicTensorCoordinates k C) :
    ∀ᶠ S : Finset (algebraicClosure ℚ k) in atTop, P.BraidedOver (fieldOfScalars S) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  obtain ⟨T,h⟩ := P.eventually_definedOver.exists
  let := numberField_fieldOfScalars T
  have a (i j : SimpleClass C) :
      ((simple k i).tensor P.binary (simple k j)).Defined
        ((simple k j).tensor P.binary (simple k i)) (β_ i.rep j.rep).hom :=
    BraidedField.crossing_defined h (Framed.simple _ C i) (Framed.simple _ C j)
  filter_upwards [P.eventually_definedOver, eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (a i j).eventually_iso] with S t b
  exact ⟨t,b⟩

/-- Specialization to a complex braided fusion category. -/
theorem eventually_braided_numberField {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (P : AlgebraicTensorCoordinates ℂ C) :
    ∀ᶠ S : Finset (algebraicClosure ℚ ℂ) in atTop, P.BraidedOver (fieldOfScalars S) :=
  eventually_braided_coordinates P

/-- All crossing and tensor coordinates descend to a single split braided
form whose comparison induces scalar extension on Hom spaces. -/
theorem exists_split_braided_form (C : Type 1) [Category.{0} C]
    [BraidedFusionCategory ℂ C] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (SplitBraidedForm K C) := by
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates ℂ C
  obtain ⟨T,h⟩ := (eventually_braided_numberField P).exists
  let K := fieldOfScalars T
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := h.braidedFusion
  let := h.toDefinedOver.forgetMonoidal
  let J := Framed.forget K C
  let : J.Braided := {
    braided X Y := by
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  exact ⟨K, numberField_fieldOfScalars T, ⟨{
    B := Framed K C, split := Framed.split K C, J := J, extension := Framed.scalarExtension K C
  }⟩⟩

/-- The field quantifier precedes the palette, the word and the source. -/
theorem exists_uniform_field (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C] :
    ∃ K : IntermediateField ℚ ℂ, NumberField K ∧ Nonempty (SplitBraidedForm K C) ∧
      ∀ {I : Type*} [Finite I] {n : ℕ} (w : Fin n → I) (A : I → C)
        [HasBiproduct A] (S : C), Nonempty (FieldForm K w A S) := by
  obtain ⟨K,hK,⟨M⟩⟩ := exists_split_braided_form C
  refine ⟨K,hK,⟨M⟩,?_⟩
  intro I _ n w A _ S
  exact M.fieldForm w A S

end CatLib.Frobenius.ColoredBraid
