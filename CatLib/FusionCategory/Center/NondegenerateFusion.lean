/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:14:22 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteMugerCriterion
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.Modular.NondegenerateSMatrix
public import CatLib.Modular.MugerNondegeneracy

/-! # Semisimplicity of the center from nondegeneracy in arbitrary characteristic

Shimizu's criterion identifies the center with a Deligne product of
split semisimple categories. Thus the transfer argument for the S-matrix
applies without a characteristic assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory FusionCenter DeligneTensorProduct
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C]

theorem fusionCategory_center_of_nondegenerate (nd : IsMugerNondegenerate C) :
    IsFusionCategory k (Center C) := by
  let := CentralEnd.finiteTensor k C
  let T := ofMultifusion k C C
  let : (centerLift k C T).IsEquivalence := factorizable_of_trivialMuger k C T nd
  let e := (centerLift k C T).asEquivalence.symm
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact { semisimple := isFiniteSemisimple_of_equivalence e (GradedVec.semisimple k) }

theorem RibbonStructure.isModular_iff_trivialMuger (r : RibbonStructure C) :
    r.IsModular k ↔ IsMugerNondegenerate C := by
  refine ⟨r.isMugerNondegenerate_of_isModular k, fun nd => ?_⟩
  let := fusionCategory_center_of_nondegenerate k nd
  exact r.isModular_of_centerFusion k nd

end CatLib
