/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:40:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AllDegreeImage
public import CatLib.FusionCategory.Frobenius.AllDegreeInsertion

/-! # Lifting the traced middle image to ordinary Hochschild homology -/

public section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory HomologicalComplex
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (B : Ind C) [MonObj B] (p : Rotation ℂ (Ind C))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind
    bimodAbelian Rotation.trace_additive

theorem insert_range_of_trace (n : ℕ) :
    traceRange B p (ordinaryMiddle B) (ordinaryInclusion B) n ≤
      LinearMap.range (homologyMap (insertion B p) n).hom := by
  rintro _ ⟨z,rfl⟩
  exact insertion_image_all B p n z

end CatLib.Frobenius.Hochschild.Bar
