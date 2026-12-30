/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:33:51 +08:00
-/
module

public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Exactness and faithfulness of tensor functors between fusion categories -/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

/-- Between fusion categories, an additive linear strong monoidal functor
automatically satisfies the exactness and faithfulness conditions. -/
theorem isTensorFunctor_of_fusion (k : Type*) [Field k] {A B : Type*} [Category* A]
    [Category* B] [FusionCategory k A] [FusionCategory k B] (F : A ⥤ B)
    [F.Additive] [F.Monoidal] [F.Linear k] : IsTensorFunctor k F := by
  let : Simple (𝟙_ A) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ B) := FusionCategory.simpleUnit k
  let (X : A) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let : PreservesFiniteColimits F := (exact_of_all_projective F).2
  exact isTensorFunctor_of_rightExactMonoidal k F (Simple.not_isZero _)

end CatLib
