/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:38:55 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.StableSubcategory
public import CatLib.FusionCategory.Grading.HallReduction
public import CatLib.FusionCategory.Grading.ImageConstituents

/-! # Hall factors under tensor equivalences and group actions -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable (k : Type*) [Field k] [IsAlgClosed k]
section
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
  (F : C ⥤ D) [F.Additive] [F.Monoidal]

theorem IsNilpotentFusion.of_dominant (nil : IsNilpotentFusion C) (dom : IsDominant F) :
    IsNilpotentFusion D := by
  apply (TensorConstituents.ofFunctor k F).nilpotent _ nil
  intro j
  obtain ⟨i,⟨r⟩⟩ := IsDominant.exists_simple_retract_of_semisimple
    (IsMultifusionCategory.semisimple (k := k))
    (IsMultifusionCategory.semisimple (k := k)) F dom j.rep
  exact ⟨i,r.i,fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ z)⟩

variable [F.Linear k] [F.Full] [F.Faithful] [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]
attribute [local instance] ClosedSimpleClasses.fusionCategory

theorem ClosedSimpleClasses.exists_image (S : ClosedSimpleClasses k C) :
    ∃ T : ClosedSimpleClasses k D, T.fpDim = S.fpDim ∧
      ∀ X : C, S.property X → T.property (F.obj X) := by
  let H := S.property.ι ⋙ F
  let ff := Functor.FullyFaithful.ofFullyFaithful H
  let := SimpleClass.fintype k S.Category
  refine ⟨FusionImage.classes k H ff,FusionImage.fpDim k H ff,fun X h => ?_⟩
  exact (FusionImage.property k H ff _).mpr ⟨⟨X,h⟩,⟨Iso.refl _⟩⟩

end
namespace ClosedSimpleClasses
variable [CharZero k] {C : Type*} [Category* C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
variable (nil : IsNilpotentFusion C)
include nil

/-- Hall subcategories are fixed by every linear tensor autoequivalence. -/
theorem hall_invariant (S : Sub) {n : ℕ} (cop : S.natOrder.Coprime n)
    (idx : (⊤ : Sub).natOrder = S.natOrder * n)
    (F : C ⥤ C) [F.Additive] [F.Monoidal] [F.Linear k] [F.IsEquivalence] :
    ∀ X : C, S.property X → S.property (F.obj X) := by
  obtain ⟨T,dim,inc⟩ := exists_image k F S
  have h : S = T := hall_unique nil le_top le_top idx cop (congrArg (fun x : ℝ => ⌊x⌋₊) dim.symm)
  rwa [← h] at inc

/-- The preimage in the equivariantization has dimension multiplied by |G|. -/
theorem hall_equivariant (G : Type*) [Group G] [Fintype G] [CategoricalGroupAction G C]
    [TensorGroupAction k G C] [Fintype (SimpleClass (EquivariantObject G C))]
    (S : Sub) {n : ℕ} (cop : S.natOrder.Coprime n)
    (idx : (⊤ : Sub).natOrder = S.natOrder * n) :
    ∃ T : ClosedSimpleClasses k (EquivariantObject G C), T.fpDim = Fintype.card G * S.fpDim := by
  exact EquivariantObject.fpDim_stable k S (fun g {_} => hall_invariant k nil S cop idx (act C g) _)

end ClosedSimpleClasses
end CatLib
