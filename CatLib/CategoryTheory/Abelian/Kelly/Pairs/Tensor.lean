/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:39:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Property
public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Small
public import CatLib.CategoryTheory.Abelian.Kelly.Deligne


/-! # The small tensor product and the criterion for existence

López Franco, [Theorems 7 and 18](https://arxiv.org/abs/1212.1545).
The tensor product is the small model of the closure under finite
colimits of the reflected representables.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct

variable (k : Type u) [CommRing k]
  (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
  [HasFiniteColimits C] [HasFiniteColimits D]
  {E : Type v} [Category.{u} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

/-- A small linear category realizing the tensor product. -/
abbrev Tensor := Representatives (Product k C D)

abbrev toTensor : Rex k (Product k C D) (Tensor k C D) :=
  along k (equivalence (Product k C D)).symm

/-- The universal separately right exact functor to the small model. -/
def tensor : Birex k C D (Tensor k C D) :=
  (precompose (pairs k C D) _).obj (toTensor k C D)

variable (E) in
theorem tensor_equivalence : (precompose (tensor k C D) E).IsEquivalence := by
  have := restrict_equivalence (k := k) (equivalence (Product k C D)).symm E
  have := universal k C D E
  exact inferInstanceAs ((restrict (toTensor k C D) E ⋙ precompose (pairs k C D) E).IsEquivalence)

/-- Theorem 7. No abelian or flatness hypothesis is used. -/
theorem isKelly : IsKelly (tensor k C D) :=
  fun A _ _ _ _ => tensor_equivalence k C D A

/-- Theorem 18 for the constructed product over an arbitrary commutative ring. -/
theorem criterion : HasDeligne k C D ↔ Nonempty (Abelian (Tensor k C D)) :=
  (isKelly k C D).criterion

section

variable (K : Type u) [Field K] (A B : Type u) [SmallCategory A] [SmallCategory B]
  [Abelian A] [Abelian B] [Linear K A] [Linear K B]

/-- The same test for the bundled Deligne product. -/
theorem deligne :
    (∃ (P : Type u) (_ : SmallCategory P) (_ : Abelian P) (_ : Linear K P),
      Nonempty (DeligneTensorProduct.{u,u+1} K A B P)) ↔ Nonempty (Abelian (Tensor K A B)) :=
  deligne_iff (isKelly K A B)

end

end CatLib.Kelly.Pairs
