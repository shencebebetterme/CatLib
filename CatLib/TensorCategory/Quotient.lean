/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.Dominance
public import CatLib.TensorCategory.Existence
public import CatLib.TensorCategory.Functor.Equivalence

@[expose] public section
open CatLib
/-!
# Surjective functors and quotients of tensor categories

* `CatLib.DominantBySimpleSubquotients F`: for an additive functor `F` between locally finite abelian
  categories over `k`, every simple object of the target is a subquotient of an object in the
  image of `F`. This is much weaker than essential surjectivity.
* `CatLib.TensorCategory.IsQuotient k C D`: for a fusion category `C` and a multifusion category `D`,
  there is a surjective tensor functor from `C` to `D`.
-/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v₁ v₂ u₁ u₂

section Quotient

/-- A multifusion category `D` is a quotient of a fusion category `C` when there is a
surjective tensor functor from `C` to `D`: a monoidal functor `F : C ⥤ D` that is a tensor
functor over `k` (linear, faithful and exact) and such that every simple object of `D` is a
subquotient of some `F X`.

Convention: `IsQuotient k C D` says that the second category `D` is a quotient of the first category `C`.

See more: egno-tensor-categories p.306 -/
def IsQuotient (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [AdmitsFusion k C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [AdmitsMultifusion k D] : Prop :=
  ∃ (F : C ⥤ D) (_ : F.Monoidal) (_ : F.Additive), IsFaithfulExactLinear k F ∧ DominantBySimpleSubquotients F

end Quotient

end CatLib.TensorCategory
