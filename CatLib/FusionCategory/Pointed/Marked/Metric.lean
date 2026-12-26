/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:07:45 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Marked.Self
public import CatLib.Modular.MugerNondegeneracy
import CatLib.FusionCategory.Pointed.Braided.IntrinsicForm
public import CatLib.FusionCategory.Pointed.UnitCount

/-! # Detecting nondegeneracy on the actual group of invertible objects -/
@[expose] public section
noncomputable section
namespace CatLib.PointedBraidedFusion
open CategoryTheory MonoidalCategory PointedBraiding AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
variable {k : Type u} [Field k] {C D E : PointedBraidedFusion k}
attribute [local instance] asBraided
attribute [local instance] Abelian.hasFiniteBiproducts
variable [IsAlgClosed k]
open BraidedCategory

theorem centralizes_units (C : PointedBraidedFusion k) (x y : U C) :
    Centralizes (rep x) (rep y) ↔ polarization (scalar C) x y = 1 :=
  PointedBraiding.centralizes_rep_iff k C.carrier x y

def simpleUnits (C : PointedBraidedFusion k) : SimpleClass C.carrier ≃ U C := by
  let : Simple (𝟙_ C.carrier) := FusionCategory.simpleUnit k
  exact simpleClassEquivTensorUnits ((inferInstance : PointedTensorCategory k C.carrier).pointed)

omit [IsAlgClosed k] in
theorem simpleUnits_one (C : PointedBraidedFusion k) : simpleUnits C (fusionUnitClass k) = 1 :=
  Units.ext (toSkeleton_eq_toSkeleton_iff.mpr ⟨fusionUnitClassRepIso k⟩)

theorem centralizes_simples (C : PointedBraidedFusion k) (i j : SimpleClass C.carrier) :
    Centralizes i.rep j.rep ↔ polarization (scalar C) (simpleUnits C i) (simpleUnits C j) = 1 := by
  let e (a : SimpleClass C.carrier) : rep (simpleUnits C a) ≅ a.rep := fromSkeletonToSkeletonIso _
  rw [← centralizes_units]
  exact ⟨fun h => ((h.of_mono_right (e j).hom).symm.of_mono_right (e i).hom).symm,
    fun h => ((h.of_mono_right (e j).inv).symm.of_mono_right (e i).inv).symm⟩

theorem metric_iff (C : PointedBraidedFusion k) :
    (∀ x : U C, (∀ y, polarization (scalar C) x y = 1) → x = 1) ↔
      IsMugerNondegenerate C.carrier :=
  PointedBraiding.metric_iff_muger k C.carrier

end CatLib.PointedBraidedFusion
