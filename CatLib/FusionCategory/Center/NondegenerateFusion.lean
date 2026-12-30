/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:14:22 +08:00
-/
module

public import CatLib.FusionCategory.BraidedResize
public import CatLib.FusionCategory.NondegenerateEquivalence
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import CatLib.TensorCategory.Center.FiniteMugerCriterion
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.FusionCategory.Center.MaschkeConverse
public import CatLib.Modular.MugerNondegeneracy

/-! # Semisimplicity of the center from nondegeneracy in arbitrary characteristic

Shimizu's criterion identifies the center with a Deligne product of
split semisimple categories. Thus the transfer argument for the S-matrix
applies without a characteristic assumption. To handle an arbitrary
object or morphism universe, first transport the braiding to a standard
fusion model, then bring semisimplicity back by the induced equivalence
of Drinfeld centers.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory FusionCenter DeligneTensorProduct
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
section
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
  [BraidedFusionCategory k C]

private theorem fusionCategory_center_of_nondegenerate_standard (nd : IsMugerNondegenerate C) :
    IsFusionCategory k (Center C) := by
  let := CentralEnd.finiteTensor k C
  let T := ofMultifusion k C C
  let : (centerLift k C T).IsEquivalence := factorizable_of_trivialMuger k C T nd
  let e := (centerLift k C T).asEquivalence.symm
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact { semisimple := isFiniteSemisimple_of_equivalence e (GradedVec.semisimple k) }

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C]

/-- The center of a nondegenerate braided fusion category over an
algebraically closed field is fusion, in arbitrary characteristic. -/
theorem fusionCategory_center_of_nondegenerate (nd : IsMugerNondegenerate C) :
    IsFusionCategory k (Center C) := by
  obtain ⟨B,c,b,⟨E⟩⟩ := BraidedFusionCategory.exists_standard_model k C
  have n : IsMugerNondegenerate B :=
    (IsMugerNondegenerate.iff_of_equivalence E.equiv.functor).mpr nd
  let := fusionCategory_center_of_nondegenerate_standard k n
  let e := linearMapEquivalence (k := k) E.symm.equiv.functor
  exact IsFusionCategory.ofMonoidalEquivalence k e.equiv

/-- A trivial Müger center forces a nonvanishing intrinsic dimension,
even with no twist and in positive characteristic. -/
theorem FusionCategory.intrinsicDim_ne_zero_of_nondegenerate (nd : IsMugerNondegenerate C) :
    TensorCategory.globalDim k C ≠ 0 :=
  (fusionCategory_center_iff k C).mp (fusionCategory_center_of_nondegenerate k nd)

end CatLib
