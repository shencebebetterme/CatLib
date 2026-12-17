/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:34:59 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupSubcategory
public import CatLib.FusionCategory.Finiteness.ColumnDual
public import CatLib.TensorCategory.Module.ExactPairFull
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Dualizing a quotient at a specified diagonal

Use the column at the specified unit summand as a module category.
Its dual is equivalent to the diagonal, and restriction along the
dominant functor embeds this dual fully faithfully into the dual over
the source. Fullness implies that the latter dual still has simple unit.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite Limits BlockMorita
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- A fully faithful tensor functor from a fusion category forces the
unit of a multifusion target to have only scalar endomorphisms. -/
@[instance_reducible] def fusionOfFullyFaithful (k : Type*) [Field k]
    {X B : Type*} [Category* X] [Category* B] [FusionCategory k X]
    [MultifusionCategory k B] (J : X ⥤ B) [J.Monoidal] [J.Linear k] [J.Full] [J.Faithful] :
    FusionCategory k B := by
  let : IsFusionCategory k B := {
    unit_scalars := bijective_algebraMap_end_of_iso (Functor.Monoidal.εIso J).symm
      ((bijective_algebraMap_end_map_iff k J (Functor.FullyFaithful.ofFullyFaithful J) _).mpr
        (IsTensorCategory.unit_scalars (k := k) (C := X))) }
  exact FusionCategory.ofExisting k B

universe u v w
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [MultifusionCategory k C]
    {D : Type w} [Category.{v} D] [FusionCategory k D]
    {U : C} [Simple U] (p : Retract U (𝟙_ C))
    (F : D ⥤ C) [F.Additive] [F.Monoidal] [IsTensorFunctor k F]

/-- Dualizing at a column turns any dominant tensor functor into a full
embedding between fusion categories. The source is Morita equivalent to
the specified diagonal, and the target to the original source. -/
theorem IsDominant.exists_column_embedding (dom : IsDominant F) :
    letI := blockFusion k p
    ∃ (X : Type (max u v)) (B : Type (max u v w)) (_ : Category.{max u v} X)
      (_ : Category.{max u v} B) (_ : FusionCategory k X) (_ : FusionCategory k B)
      (J : X ⥤ B) (_ : J.Additive) (_ : J.Monoidal) (_ : J.Linear k) (_ : J.Full),
      HaveEquivalentCenters k (Block p p) X ∧ HaveEquivalentCenters k D B := by
  let := blockFusion k p
  let := columnLinear k p
  let := columnFinite k p
  let := RestrictAction.action F (Column p)
  let := RestrictAction.linearOfTensorFunctor F (Column p) k
  let X := (DualModuleCategory C (Column p) k)ᴹᵒᵖ
  let B := (DualModuleCategory D (Column p) k)ᴹᵒᵖ
  let : FusionCategory k X := FusionCenter.columnDualFusion k p
  let := DualModuleCategory.multifusion (C := D) k (column_semisimple k p)
  let : MultifusionCategory k B :=
    MultifusionCategory.reverseTensor k (DualModuleCategory D (Column p) k)
  let H := dualTensorFunctor k F (Column p)
  let : H.Full := dualTensorFunctor_full_of_dominant (k := k) (M := Column p) (F := F) dom
  let : H.Faithful := inferInstanceAs (dualTensorFunctor k F (Column p)).Faithful
  let : H.Additive := inferInstanceAs (dualTensorFunctor k F (Column p)).Additive
  let : H.Linear k := inferInstanceAs ((dualTensorFunctor k F (Column p)).Linear k)
  let : H.Monoidal := inferInstanceAs (dualTensorFunctor k F (Column p)).Monoidal
  let J := reversedFunctor H
  let : J.Additive := inferInstanceAs (unmopFunctor _ ⋙ H ⋙ mopFunctor _).Additive
  let : J.Linear k := inferInstanceAs ((unmopFunctor _ ⋙ H ⋙ mopFunctor _).Linear k)
  let : J.Monoidal := inferInstanceAs (reversedFunctor H).Monoidal
  let : (unmopFunctor (DualModuleCategory C (Column p) k)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_functor
  let : (mopFunctor (DualModuleCategory D (Column p) k)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_inverse
  let : J.Full := inferInstanceAs (unmopFunctor _ ⋙ H ⋙ mopFunctor _).Full
  let : J.Faithful := inferInstanceAs (unmopFunctor _ ⋙ H ⋙ mopFunctor _).Faithful
  let : FusionCategory k B := fusionOfFullyFaithful k J
  refine ⟨X,B,inferInstance,inferInstance,inferInstance,inferInstance,J,inferInstance,
    inferInstance,inferInstance,inferInstance,?_,?_⟩
  · let := diagonalEquivalenceLinear k p
    let := diagonalEquivalenceMonoidal k p
    exact HaveEquivalentCenters.ofTensorEquivalence (diagonalEquivalence k p)
  · let : (CategoryTheory.Equivalence.refl : B ≌ B).functor.Linear k := ⟨fun _ _ => rfl⟩
    let e := MoritaDualEquivalence.ofReverse (C := D) (M := Column p) k
      (CategoryTheory.Equivalence.refl : B ≌ B)
    exact HaveEquivalentCenters.ofLinear (e.braidedCenterEquivalenceOfFaithful e.faithful)

end CatLib
