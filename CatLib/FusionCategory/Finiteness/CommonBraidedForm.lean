/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:29:02 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.FieldBraiding
public import CatLib.FusionCategory.Finiteness.ExtendedFusion

/-! # A common braided form for a category and its complex realization

The comparison functors are faithful, essentially surjective and
semilinear. The common objects include specified preimages of every
simple class. Thus one can compare identities of morphisms before and
after extension, including identities involving the crossing itself.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Semisimple
open scoped Classical ScalarExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- A comparison functor from a common field of definition. -/
structure BraidedBaseChange (K k : Type) [Field K] [Field k]
    (B C : Type 1) [Category.{0} B] [Category.{0} C]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C] where
  field : K →+* k
  F : B ⥤ C
  [additive : F.Additive]
  [braided : F.Braided]
  [faithful : F.Faithful]
  [essSurj : F.EssSurj]
  map_smul {X Y : B} (a : K) (f : X ⟶ Y) : F.map (a • f) = field a • F.map f
  finrank (X Y : B) : Module.finrank K (X ⟶ Y) = Module.finrank k (F.obj X ⟶ F.obj Y)

attribute [instance] BraidedBaseChange.additive BraidedBaseChange.braided
  BraidedBaseChange.faithful BraidedBaseChange.essSurj

/-- A common form with a bijection of simples and chosen lifts of
simple representatives to the middle category. -/
structure CommonBraidedForm (k l : Type) [Field k] [Field l]
    (C D : Type 1) [Category.{0} C] [Category.{0} D]
    [BraidedFusionCategory k C] [BraidedFusionCategory l D] where
  K : Type
  [field : Field K]
  [zero : CharZero K]
  [closed : IsAlgClosed K]
  B : Type 1
  [category : Category.{0} B]
  [fusion : BraidedFusionCategory K B]
  left : BraidedBaseChange K k B C
  right : BraidedBaseChange K l B D
  labels : SimpleClass C ≃ SimpleClass D
  lift : SimpleClass C → B
  leftIso (i : SimpleClass C) : i.rep ≅ left.F.obj (lift i)
  rightIso (i) : (labels i).rep ≅ right.F.obj (lift i)

attribute [instance] CommonBraidedForm.field CommonBraidedForm.zero CommonBraidedForm.closed
  CommonBraidedForm.category CommonBraidedForm.fusion

section Complex
variable {k K : Type} [Field k] [Field K] [CharZero K] [IsAlgClosed K] [Algebra K ℂ]
    {B C : Type 1} [Category.{0} B] [Category.{0} C]
    [BraidedFusionCategory K B] [BraidedFusionCategory k C]
    {I : Type} [Finite I]

private theorem complex_of_base (a : BraidedBaseChange K k B C) (d : SchurGenerators K I B)
    (e : I ≃ SimpleClass C) (t : ∀ i : SimpleClass C, i.rep ≅ a.F.obj (d.obj (e.symm i))) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D),
      Nonempty (CommonBraidedForm k ℂ C D) := by
  let := ScalarExtension.fusion ℂ d
  let := BraidedFusionCategory.ofExisting ℂ (ScalarExtension K ℂ B)
  let b : BraidedBaseChange K ℂ B (ScalarExtension K ℂ B) :=
    { field := algebraMap K ℂ, F := ScalarExtension.of K ℂ B
      map_smul := ScalarExtension.of_smul K ℂ B
      finrank := fun X Y => (ScalarExtension.finrank (K := K) ℂ X Y).symm }
  exact ⟨ScalarExtension K ℂ B,inferInstance,inferInstance,⟨{
    K := K, B := B, left := a, right := b
    labels := e.symm.trans (ScalarExtension.simpleEquiv ℂ d)
    lift := fun i => d.obj (e.symm i)
    leftIso := t
    rightIso := fun i => ScalarExtension.repIso ℂ d (e.symm i) }⟩⟩

end Complex

/-- Every braided fusion category in characteristic zero has a complex
model preserving its full set of simple objects and its braiding. -/
theorem BraidedFusionCategory.exists_complex_form (k : Type) [Field k] [CharZero k]
    [IsAlgClosed k] (C : Type 1) [Category.{0} C] [BraidedFusionCategory k C] :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : BraidedFusionCategory ℂ D),
      Nonempty (CommonBraidedForm k ℂ C D) := by
  obtain ⟨P⟩ := MultifusionCategory.exists_algebraic_coordinates k C
  obtain ⟨S,h⟩ := P.eventually_braidedOver.exists
  let K := fieldOfEntries S
  obtain ⟨ι⟩ := exists_complex_ringHom_of_countable K
  let := ι.toAlgebra
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let B := Framed K C
  let := h.braidedFusion
  let := h.toDefinedOver.forgetMonoidal
  let := (Framed.scalarExtension K C).essSurj
  let j := Framed.forget K C
  let bj : j.Braided := {
    braided := fun X Y => by
      change 𝟙 _ ≫ (β_ X.obj Y.obj).hom = (β_ X.obj Y.obj).hom ≫ 𝟙 _
      rw [Category.id_comp,Category.comp_id] }
  let e := (equivShrink.{0} (SimpleClass C)).symm
  let d := Framed.reindex (Framed.generators K C) e
  let a : BraidedBaseChange K k B C :=
    { field := algebraMap K k, F := j, braided := bj, map_smul := fun _ _ => rfl,
      finrank := Framed.finrank }
  let : Finite (Shrink.{0} (SimpleClass C)) := Finite.of_equiv _ e.symm
  exact complex_of_base a d e fun i => eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply i).symm)

end CatLib
