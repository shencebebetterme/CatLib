/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Factorizable braided finite tensor categories.
-/
public import CatLib.TensorCategory.DeligneTensor
public import CatLib.TensorCategory.Center.Fusion.Embedding

@[expose] public section
/-! # Factorizability -/

noncomputable section

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory

universe w v u

/-- The functor of two variables `(X, Y) ↦ (X ⊗ Y, σ)` to the Drinfeld centre, with
`σ_W = (c_{X,W} ⊗ Y) ∘ (X ⊗ c_{W,Y}⁻¹)`: the tensor product in the centre of `X` with the
half-braiding `c_{X,-}` and of `Y` with the half-braiding `c_{-,Y}⁻¹`.

See more: shimizu-non-degeneracy-conditions p.10 -/
def factorizationBifunctor (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] :
    C ⥤ C ⥤ DrinfeldCenter C :=
  DrinfeldCenter.ofBraided C ⋙ curriedTensor (DrinfeldCenter C) ⋙
    (Functor.whiskeringLeft C (DrinfeldCenter C) (DrinfeldCenter C)).obj
      (DrinfeldCenter.ofReverseBraided C)

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The functor `G : C ⊠ C^rev ⥤ Z(C)`: `T` exhibits `P` as the Deligne tensor product of `C`
with itself, and `G` is `k`-linear and right exact and sends `X ⊠ Y` to `(X ⊗ Y, σ)`, naturally
in `X` and `Y`.

Convention: `C^rev` has the same underlying linear category as `C`, so `C ⊠ C^rev` is given by a universal right exact bilinear functor from `C × C`; the tensor structure of `G` is not used.

See more: shimizu-non-degeneracy-conditions p.10 -/
structure IsFactorizationFunctor [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
    {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] (T : C ⥤ C ⥤ P)
    (G : P ⥤ DrinfeldCenter C) : Prop where
  /-- `T` is the Deligne tensor product. -/
  isDeligneTensorProduct : IsDeligneTensorProduct k T
  /-- `G` is additive. -/
  additive : G.Additive
  /-- `G` is `k`-linear. -/
  linear : G.Linear k
  /-- `G` is right exact. -/
  preservesFiniteColimits : Limits.PreservesFiniteColimits G
  /-- `G` has the prescribed values on the objects `X ⊠ Y`. -/
  nonempty_iso : Nonempty
    (T ⋙ (Functor.whiskeringRight C P (DrinfeldCenter C)).obj G ≅ factorizationBifunctor C)

end CatLib.TensorCategory
