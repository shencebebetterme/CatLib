/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:43:33 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Presentation
public import CatLib.Models.TambaraYamagami.Reconstruction
public import CatLib.Models.TambaraYamagami.Commutativity

/-! # Classification of Tambara–Yamagami fusion categories

Start with a split fusion category whose simple objects are indexed by
`A ⊔ {m}`. The rules are `a ⊗ b = a + b`, `a ⊗ m = m = m ⊗ a` and
`m ⊗ m = ⨁ a, a`. They imply that the original group law is commutative.
The equivalence below recovers the entire tensor category. The separate
theorem `equivalent_iff` identifies the ambiguity in the recovered pair.

Reference: D. Tambara and S. Yamagami, *Tensor categories with fusion rules
of self-duality for finite abelian groups*, J. Algebra 209 (1998), 692–707.
-/

@[expose] public section

universe z
namespace CatLib.TambaraYamagami
open CategoryTheory

variable {A : Type z} [Fintype A] [DecidableEq A] (k : Type z) [Field k]
    {C : Type*} [CategoryTheory.Category.{z} C] [FusionCategory k C]

section Group
variable [AddGroup A] (e : Label A ≃ SimpleClass C) (split : IsSplit k C)
    (hmul : ∀ a b c : Label A, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c)

include e split hmul in
/-- The pentagon and invertibility of the associator force `a + b = b + a`
in the group of labels. No commutativity is assumed here. -/
theorem add_comm_of_fusion (a b : A) : a + b = b + a :=
  add_comm_of_associativity (presentationOfFusion k e split hmul).constraints a b

/-- The resulting commutative group retains the given group operations. -/
@[instance_reducible] def commutativeGroupOfFusion : AddCommGroup A where
  __ := ‹AddGroup A›
  add_comm := add_comm_of_fusion k e split hmul

end Group

section Abelian
variable [AddCommGroup A] (e : Label A ≃ SimpleClass C)
    (hmul : ∀ a b c : Label A, fusionMultiplicity k (e a).rep (e b).rep (e c).rep = fusion a b c)

include e hmul

/-- Existence in the Tambara–Yamagami classification. The simple fusion rules
alone determine a split fusion category up to the choice of a nondegenerate
symmetric bicharacter `χ` and a scalar `τ` with `|A| * τ ^ 2 = 1`. -/
theorem classification_of_split (split : IsSplit k C) :
    ∃ (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : C ≌ Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear k :=
  reconstruct (presentationOfFusion k e split hmul)

/-- Over an algebraically closed field the category is automatically split.
The witness is a linear strong monoidal equivalence `C ≌ TY(A,χ,τ)`. -/
theorem classification [IsAlgClosed k] :
    ∃ (χ : A → A → kˣ) (τ : k) (_ : IsParameterPair χ τ)
      (E : C ≌ Category χ τ), Nonempty E.functor.Monoidal ∧ E.functor.Linear k :=
  classification_of_split k e hmul (split_of_isAlgClosed C k)

end Abelian
end CatLib.TambaraYamagami
