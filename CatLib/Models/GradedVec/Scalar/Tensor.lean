/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Recognition
/-
Graded vector spaces in the matrix model: the tensor category structure, for every group.
-/
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion.Properties
public import CatLib.Models.GradedVec.Scalar.DirectSum

@[expose] public section
open CatLib
/-!
# `Vec_G^ω` is a tensor category

For every group `G`, finite or not, every field `k` and every 3-cocycle `ω`, the category
`CatLib.TensorCategory.VecG k ω` of finite-dimensional graded vector spaces is a tensor category over `k`:
it is locally finite, rigid, and the endomorphisms of the unit object are the scalars.  When
`G` is infinite it has infinitely many classes of simple objects, so it is not a fusion
category.
-/

universe u v

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

variable {k : Type u} [Field k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- For every group `G` and every field `k`, the category `Vec_G^ω` is a tensor category. -/
theorem isTensor : AdmitsTensor k (VecG k ω) :=
  ((SemisimpleAbelian.isLocallyFinite_of_family k (single k ω)
      (fun _ _ f => or_iff_not_imp_left.2 fun hf => isIso_of_ne_zero_single f hf)
      (fun _ _ => finite_hom _ _) exists_bicone_single).multitensor
    ⟨inferInstance⟩ inferInstance inferInstance).tensor unit_end

end VecG

end CatLib.TensorCategory
