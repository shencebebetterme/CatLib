/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 14:48:20 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Polyad.Center.LeftFusion
public import CatLib.CategoryTheory.Monoidal.Polyad.Center.RightFusion
public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Modules
public import CatLib.CategoryTheory.Monoidal.Polyad.Center.Relative
public import CatLib.CategoryTheory.Monoidal.Polyad.Fundamental
public import CatLib.TensorCategory.TensorStructure
public import CatLib.TensorCategory.Module.MatrixAlgebraLeft

/-! # Faithful grading and the fundamental theorem -/

@[expose] public section
noncomputable section
namespace CatLib.GradedCentralizer
open CategoryTheory MonoidalCategory Category HopfDouble
set_option backward.isDefEq.respectTransparency false
variable {G C : Type*} [Group G] [Category* C] [MonoidalCategory C]
    (S : GradedCentralizer G C) {g h k l m n : G} {A B E X Y Z : C}
open Limits
variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C] [Simple (𝟙_ C)]
    [S.DualClosed] [S.Decomposes]

/-- Faithfulness is nonvanishing of every graded component. -/
def Faithful : Prop := ∀ g, ∃ A, S.P g A ∧ 𝟙 A ≠ 0

omit [RigidCategory C] [Simple (𝟙_ C)] [S.DualClosed] [S.Decomposes] in
theorem unit_nonzero (h : S.Faithful) (g : G) : 𝟙 (S.obj g (𝟙_ C)) ≠ 0 := by
  obtain ⟨A,a,n⟩ := h g
  intro z
  have e : S.counit g = 0 := by rw [← id_comp (S.counit g),z,Limits.zero_comp]
  have d := S.part_counit a
  rw [e,MonoidalPreadditive.whiskerLeft_zero,Limits.comp_zero,trivial] at d
  apply n
  simpa using congrArg (fun f => (λ_ A).inv ≫ f ≫ (ρ_ A).hom) d.symm

omit [S.DualClosed] [S.Decomposes] in
theorem transitive (h : S.Faithful) : S.polyad.Transitive := by
  intro i j g
  let B := S.obj g (𝟙_ C)
  let := (coevaluation_mono_evaluation_epi B (Bᘁ) (S.unit_nonzero h g)).2
  let : (tensorLeft B).Faithful := ModuleInternalHom.faithfulTensorLeftOfGenerator B (by
    intro Y
    refine ⟨Y ⊗ (Bᘁ), (α_ _ _ _).hom ≫ Y ◁ ε_ B (Bᘁ) ≫ (ρ_ _).hom,?_⟩
    have : Epi (Y ◁ ε_ B (Bᘁ)) := (tensorLeft Y).map_epi _
    infer_instance)
  exact (show (tensorLeft B).ReflectsIsomorphisms from ⟨fun f _ => by
    have : Mono f := (tensorLeft B).mono_of_mono_map inferInstance
    have : Epi f := (tensorLeft B).epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi f⟩)

instance tensorExact : Polyad.TensorExact C where
  left _ := ⟨fun _ _ _ _ _ => by infer_instance⟩
  right _ := ⟨fun _ _ _ _ _ => by infer_instance⟩

abbrev lifted : Polyad (fun _ : SingleObj G => S.neutral) := S.polyad.lift

omit [S.Decomposes] in
theorem lifted_action (h : S.Faithful) : S.lifted.Strong ∧ S.lifted.ActionType :=
  S.polyad.fundamental_left S.leftHopf (S.transitive h)

end CatLib.GradedCentralizer
