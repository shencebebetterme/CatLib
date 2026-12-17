/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:41:16 +08:00
-/
module

public import CatLib.FusionCategory.ColumnOrthogonality
public import CatLib.FusionCategory.RestrictedRegularAction
public import CatLib.LinearAlgebra.RankOrthogonalColumns
public import CatLib.TensorCategory.Module.Indecomposable

/-! # Rank of the nonspherical S-matrix on a fusion subcategory (EGNO 8.20.7–11) -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib.BraidedFusionTrace
open scoped Classical MonoidalLeftAction
namespace CatLib.ClosedSimpleClasses
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass C)] (ψ : 𝟭 C ≅ doubleDual C)
local notation "D" => centralizerClasses k S.property

/-- The rows range over simples of the subcategory, and the columns over all ambient simples. -/
def restrictedSMatrix : Matrix S.Label (SimpleClass C) k :=
  Matrix.of fun x y => normalizedS k ψ x.val.rep y.rep

/-- Equation (8.79), the squared-norm pairing of functions on the subcategory's simple labels. -/
def columnForm : LinearMap.BilinForm k (S.Label → k) :=
  weightedCoordinateForm (fun x => squaredNormOfIso k (ψ.app x.val.rep)) S.dualLabel

/-- Moving the dual to the column color gives the pairing calculated by the Verlinde formula. -/
theorem columnForm_apply (y z : SimpleClass C) :
    S.columnForm ψ ((S.restrictedSMatrix ψ).col y) ((S.restrictedSMatrix ψ).col z) =
      S.columnPair ψ y.rep z.rep := by
  apply Finset.sum_congr rfl
  intro x _
  let := simple_rightDual k x.val.rep
  let e : (fusionDualClass k x.val).rep ≅ (x.val.repᘁ : C) := SimpleClass.repOfIso _
  change _ * (_ * normalizedS k ψ (fusionDualClass k x.val).rep z.rep) =
    _ * (_ * normalizedS k ψ x.val.rep (z.repᘁ : C))
  rw [normalizedS_congr k ψ e (Iso.refl _), normalizedS_rightDual]
  rfl

local instance : FusionCategory k (D).Category := (D).fusionCategory
local instance : MonoidalLeftAction (D).Category C := RestrictAction.action (D).property.ι C
local instance : LinearModuleCategory (D).Category C k := tensorFunctor_restrictedRegularLinear k (D).property.ι

/-- The restricted action is exact because every object of the ambient fusion category is projective. -/
theorem centralizerActionExact : IsExactModuleAction (D).Category C :=
  fun _ _ _ => FusionCategory.projective k _

/-- Chapter 7's actual quotient indexing the indecomposable summands of the restricted action. -/
abbrev CentralizerComponent := ActionOrbit k S.centralizerActionExact

/-- Send a simple label to its indecomposable module component. -/
def centralizerComponent (y : SimpleClass C) : S.CentralizerComponent :=
  Quotient.mk _ y

theorem component_eq_iff (y z : SimpleClass C) :
    S.centralizerComponent y = S.centralizerComponent z ↔ y ∈ simpleActionOrbit (D).Category z := by
  constructor
  · intro h
    have h' : ActionReachable (D).Category z y := Quotient.exact h.symm
    exact h'.exists_translate_epi k S.centralizerActionExact
  · rintro ⟨W,f,hf⟩
    exact (Quotient.sound (s := actionOrbitSetoid k S.centralizerActionExact)
      (ActionReachable.of_epi (L := W) f)).symm

/-- EGNO 8.20.9, for the bilinear form actually displayed in (8.79). -/
theorem columnForm_eq_zero_iff [CharZero k] (y z : SimpleClass C) :
    S.columnForm ψ ((S.restrictedSMatrix ψ).col y) ((S.restrictedSMatrix ψ).col z) = 0 ↔
      S.centralizerComponent y ≠ S.centralizerComponent z := by
  rw [S.columnForm_apply, S.columnPair_eq_zero_iff, ne_eq, S.component_eq_iff]

/-- The rank counts centralizer components, with no spherical or pivotal structure. -/
theorem rank_restrictedSMatrix [CharZero k] :
    (S.restrictedSMatrix ψ).rank = Nat.card S.CentralizerComponent := by
  let := Fintype.ofFinite S.CentralizerComponent
  rw [Nat.card_eq_fintype_card]
  apply rank_eq_card_of_column_pairing _ (S.columnForm ψ) S.centralizerComponent Quotient.mk_surjective
  · intro i j h
    exact funext (S.normalizedS_eq_on_component ψ i j ((S.component_eq_iff i j).mp h))
  · exact S.columnForm_eq_zero_iff ψ

/-- If the whole normalized S-matrix is invertible, the restricted rows are independent. -/
theorem card_centralizerComponents_of_isUnit [CharZero k]
    (h : IsUnit (Matrix.of fun i j : SimpleClass C => normalizedS k ψ i.rep j.rep)) :
    Nat.card S.CentralizerComponent = Nat.card (SimpleClass S.Category) := by
  rw [← S.rank_restrictedSMatrix ψ, Nat.card_congr S.simpleEquiv, Nat.card_eq_fintype_card]
  exact (Matrix.linearIndependent_row_iff_isUnit.mpr h).comp Subtype.val Subtype.val_injective |>.rank_matrix

end CatLib.ClosedSimpleClasses
