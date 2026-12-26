/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:06:44 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.FusionCategory.Unitarity.Braiding.Inverse
public import Canon.Lemmas.TensorCat.Unitary
import Canon.Lemmas.TensorCat.Unitarise.SemisimpleCStarBridge

/-! # Positive daggers and C*-structures on fusion categories

CatLib includes Banach norms in its C*-structure. The other model only
records algebraic positivity. A matrix representation on the spaces of
morphisms from simples supplies the missing operator norms.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C]

section FromCatLib
variable [Preadditive C] [Linear ℂ C] [CStarCategory C]

/-- The same dagger, now bundled as a conjugate-linear map. -/
@[instance_reducible] def tensorDagger : TensorCat.DaggerCategory C where
  dagger := {
    toFun := dagger
    map_add' := CStarCategory.dagger_add
    map_smul' := CStarCategory.dagger_smul }
  dagger_comp := DaggerCategory.dagger_comp
  dagger_dagger := DaggerCategory.dagger_dagger

end FromCatLib

theorem isUnitaryBraided [UnitaryFusionCategory C] [BraidedCategory C] :
    letI := isFusion ℂ C
    letI := tensorDagger C
    TensorCat.IsUnitaryBraidedFusion C := by
  let := isFusion ℂ C
  let := tensorDagger C
  exact {
    eq_zero_of_dagger_comp_self := fun f => (CStarCategory.dagger_comp_eq_zero_iff f).mp
    exists_comp_dagger_eq := CStarCategory.comp_dagger_positive
    dagger_tensorHom := UnitaryMonoidalCategory.tensor_dagger
    dagger_associator := UnitaryMonoidalCategory.associator_unitary
    dagger_leftUnitor := UnitaryMonoidalCategory.leftUnitor_unitary
    dagger_rightUnitor := UnitaryMonoidalCategory.rightUnitor_unitary
    dagger_braiding := Unitary.automatic_braiding }

section ToCatLib
variable [Preadditive C] [Linear ℂ C] [TensorCat.DaggerCategory C]

/-- Forget the linear structure of a dagger. -/
@[instance_reducible] def underlyingDagger : DaggerCategory C where
  dagger := TensorCat.DaggerCategory.dagger
  dagger_id := TensorCat.DaggerCategory.dagger_id
  dagger_comp := TensorCat.DaggerCategory.dagger_comp
  dagger_dagger := TensorCat.DaggerCategory.dagger_dagger

variable [MonoidalCategory C] [TensorCat.IsFusion ℂ C] [TensorCat.IsUnitaryFusion C]

/-- Complete the given positive dagger, keeping the category, tensor product,
morphisms and dagger fixed. -/
theorem exists_cstar :
    ∃ c : CStarCategory C, c.toDaggerCategory = underlyingDagger C := by
  let : TensorCat.IsCStarCat C :=
    ⟨TensorCat.IsUnitaryFusion.eq_zero_of_dagger_comp_self,
      fun ⦃_ _⦄ f => TensorCat.IsUnitaryFusion.exists_comp_dagger_eq f⟩
  let := TensorCat.IsSemisimpleCStarCategory.of_isCStarCat C
  obtain ⟨N,sep,_,comp,sq⟩ := TensorCat.IsCStarCategory.exists_cstarNorm (C := C)
  let n (X Y : C) : Norm (X ⟶ Y) := ⟨N X Y⟩
  let core (X Y : C) : letI := n X Y; NormedSpace.Core ℂ (X ⟶ Y) := by
    let := n X Y
    exact {
      norm_nonneg f := apply_nonneg (N X Y) f
      norm_smul r f := (N X Y).smul' r f
      norm_triangle f g := map_add_le_add (N X Y) f g
      norm_eq_zero_iff f := ⟨sep X Y f, fun h => h ▸ map_zero (N X Y)⟩ }
  refine ⟨{
    toDaggerCategory := underlyingDagger C
    dagger_add := fun _ _ => map_add TensorCat.DaggerCategory.dagger _ _
    dagger_smul := fun _ _ => map_smulₛₗ TensorCat.DaggerCategory.dagger _ _
    homNorm := n
    normCore := core
    complete := fun X Y => ?_
    norm_comp_le := comp _ _ _
    norm_comp_dagger := sq _ _
    comp_dagger_positive := TensorCat.IsUnitaryFusion.exists_comp_dagger_eq }, rfl⟩
  let := n X Y
  let := NormedAddCommGroup.ofCore (core X Y)
  let := NormedSpace.ofCore (core X Y)
  have : Module.Finite ℂ (X ⟶ Y) := TensorCat.IsLocallyFinite.finite_hom _ _
  exact FiniteDimensional.complete ℂ (X ⟶ Y)

theorem exists_unitary :
    ∃ _ : CStarCategory C, UnitaryMonoidalCategory C := by
  obtain ⟨c,h⟩ := exists_cstar C
  refine ⟨c, ?_⟩
  rw [h]
  let : DaggerCategory C := underlyingDagger C
  exact {
    tensor_dagger := TensorCat.IsUnitaryFusion.dagger_tensorHom
    associator_unitary := TensorCat.IsUnitaryFusion.dagger_associator
    leftUnitor_unitary := TensorCat.IsUnitaryFusion.dagger_leftUnitor
    rightUnitor_unitary := TensorCat.IsUnitaryFusion.dagger_rightUnitor }

end ToCatLib
end CatLib.QuantumTopology
