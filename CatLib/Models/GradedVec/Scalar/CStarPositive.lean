/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces over the complex numbers form a C*-category, for every group.
-/
public import CatLib.FusionCategory.Unitarity.CStar.Defs.Properties
public import CatLib.Models.GradedVec.Scalar.Tensor
public import CatLib.Models.GradedVec.Scalar.Unitary

@[expose] public section
open CatLib
/-!
# The conjugate transpose of `Vec_G^ω` is C*-positive

For every group `G`, finite or not, and every 3-cocycle `ω`, every `f ≫ f†` of `Vec_G^ω` over
the complex numbers is `g ≫ g†` for an endomorphism `g`.

* `CatLib.TensorCategory.VecG.isCStarPositive`: the positivity law.
* `CatLib.TensorCategory.VecG.isCStarCat`: the two positivity laws.
* `CatLib.TensorCategory.VecG.isSemisimple`: every object is a direct sum of simple objects.
-/

universe v

open CategoryTheory

namespace CatLib.TensorCategory

namespace VecG

variable {G : Type v} [Group G] (ω : groupCohomology.mulCocycles₃ G ℂˣ)

/-- For every group, the conjugate transpose of `Vec_G^ω` is C*-positive. -/
theorem isCStarPositive : IsCStarPositive (VecG ℂ ω) :=
  fun _ _ f => (exists_adjoint_eq_self_sqrt f).imp fun _ h => h.2

/-- For every group, `Vec_G^ω` over the complex numbers satisfies both positivity laws of a
C*-category. -/
theorem isCStarCat : PositiveDagger (VecG ℂ ω) :=
  { eq_zero_of_dagger_comp_self := fun f h => eq_zero_of_adjoint_comp_self f h
    cstarPositive := isCStarPositive ω }

/-- For every group and every field, every object of `Vec_G^ω` is a finite direct sum of simple
objects. -/
theorem isSemisimple {k : Type*} [Field k] {H : Type v} [Group H]
    (η : groupCohomology.mulCocycles₃ H kˣ) : HasSimpleBiproducts (VecG k η) :=
  SemisimpleAbelian.isSemisimple_of_family (single k η)
    (fun _ _ f => or_iff_not_imp_left.2 fun hf => isIso_of_ne_zero_single f hf) exists_bicone_single

end VecG

end CatLib.TensorCategory
