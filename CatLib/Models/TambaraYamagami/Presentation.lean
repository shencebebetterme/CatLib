/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:42:04 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.PresentationOfSimples
public import CatLib.Models.TambaraYamagami.Channels

/-! # From the Tambara–Yamagami fusion rules to graded spaces

A simple labelling with `a ⊗ b ≅ a + b`, `a ⊗ m ≅ m ≅ m ⊗ a` and
`m ⊗ m ≅ ⨁ a, a` determines a graded presentation. The associator is pulled
back from the given category, independently of the choice of a bicharacter or a sign.

See Tambara–Yamagami, *Tensor categories with fusion rules of self-duality
for finite abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public section

universe z
noncomputable section

open CategoryTheory
namespace CatLib.TambaraYamagami

variable {A : Type z} [AddGroup A] [DecidableEq A] [Fintype A]
  (k : Type z) [Field k] {C : Type*} [Category.{z} C] [FusionCategory k C]
  (e : Label A ≃ SimpleClass C) (split : IsSplit k C)
  (hmul : ∀ a b c : Label A, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c)

omit [Fintype A] in
include hmul in
/-- The fusion rules alone force the unit of `C` to have label `.grp 0`. -/
theorem unit_eq_of_fusion : e (.grp 0) = fusionUnitClass (C := C) k :=
  (rules A).unit_eq_of_multiplicities k e fun a b c => (hmul a b c).trans (slots_card a b c).symm

/-- A split fusion category with the Tambara–Yamagami table has a graded
presentation with the tensor product of `rules A`. -/
def presentationOfFusion : (rules A).Presentation k C :=
  (rules A).presentationOfMultiplicities k e split fun a b c =>
    (hmul a b c).trans (slots_card a b c).symm

/-- Under `presentationOfFusion` the degree-`a` line maps to the representative
of the originally specified simple class `e a`. -/
def presentationOfFusionLineIso (a : Label A) :
    (presentationOfFusion k e split hmul).equivalence.functor.obj (GradedVec.line k a) ≅
      (e a).rep :=
  SimpleClass.gradedEquivalenceLineIso e split (IsMultifusionCategory.semisimple (k := k)) a

end CatLib.TambaraYamagami
