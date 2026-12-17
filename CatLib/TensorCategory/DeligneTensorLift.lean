/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:17:33 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneFunctor
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! # Tensor multiplication lifted to a Deligne product (EGNO 4.6.1)

The universal property gives a right exact linear multiplication functor T
on the Deligne square. Its exterior product with a second such functor is
the middle step of EGNO's construction, with the two factors already grouped.
Exactness of the lift and coherent regrouping of arbitrary iterated Deligne
products require further results from §1.11.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v u' v' w t

section
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

/-- The multiplication of a multiring category is bilinear and separately right exact. -/
def MultiringCategory.tensorBilinear : RightExactBilinearFunctor k C C C := by
  refine ⟨tensor C, ?_, ?_⟩
  · intro Y
    have h : PreservesFiniteColimits (tensorRight Y) :=
      (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr fun S hs =>
        ⟨(MultiringCategory.exact_right (k := k) Y S hs).exact,
          (MultiringCategory.exact_right (k := k) Y S hs).epi_g⟩
    apply rightExactLinear_of_iso (F := tensorRight Y) ⟨h, inferInstance⟩
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro X Z f
    change (f ▷ Y) ≫ 𝟙 _ = 𝟙 _ ≫ (f ⊗ₘ 𝟙 Y)
    simp
  · intro X
    have h : PreservesFiniteColimits (tensorLeft X) :=
      (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr fun S hs =>
        ⟨(MultiringCategory.exact_left (k := k) X S hs).exact,
          (MultiringCategory.exact_left (k := k) X S hs).epi_g⟩
    apply rightExactLinear_of_iso (F := tensorLeft X) ⟨h, inferInstance⟩
    refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
    intro Y Z f
    change (X ◁ f) ≫ 𝟙 _ = 𝟙 _ ≫ (𝟙 X ⊗ₘ f)
    simp

end

namespace DeligneTensorProduct
variable {k : Type*} [Field k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
  {A : Type*} [Category* A] [Abelian A] [Linear k A]
  (S : DeligneTensorProduct.{v,u} k C C A)

/-- The functor T_C of EGNO 4.6.1, from the Deligne square back to C. -/
def tensorLift : RightExactLinearFunctor k A C :=
  S.lift (MultiringCategory.tensorBilinear k C)

/-- Restriction of T_C is naturally isomorphic to the original tensor bifunctor. -/
def tensorLiftIso : S.tensor.obj ⋙ S.tensorLift.obj ≅ MonoidalCategory.tensor C :=
  S.liftIso (MultiringCategory.tensorBilinear k C)

variable {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MultiringCategory k D]
  {B R : Type*} [Category* B] [Category* R] [Abelian B] [Abelian R] [Linear k B] [Linear k R]
  {P : Type w} [Category.{t} P] [Abelian P] [Linear k P]
  (T : DeligneTensorProduct.{v',u'} k D D B)
  (U : DeligneTensorProduct.{t,w} k A B R) (V : DeligneTensorProduct k C D P)

/-- Multiplication on the regrouped product (C ⊠ C) ⊠ (D ⊠ D). -/
def factorwiseMultiplication : RightExactLinearFunctor k R P :=
  U.mapFunctors V S.tensorLift T.tensorLift

/-- On pure quadruples this multiplication is naturally
(X ⊗ X′) ⊠ (Y ⊗ Y′), with the factors grouped as in the book. -/
def factorwiseMultiplicationIso :
    (S.tensor.obj.prod T.tensor.obj ⋙ U.tensor.obj) ⋙
        (S.factorwiseMultiplication T U V).obj ≅
      (MonoidalCategory.tensor C).prod (MonoidalCategory.tensor D) ⋙ V.tensor.obj :=
  Functor.isoWhiskerLeft (S.tensor.obj.prod T.tensor.obj)
      (U.mapFunctorsIso V S.tensorLift T.tensorLift) ≪≫
    Functor.isoWhiskerRight (NatIso.prod S.tensorLiftIso T.tensorLiftIso) V.tensor.obj

/-- EGNO's permutation (23) on the four original inputs, before taking
exterior products. This uses only the ordinary product of categories. -/
def groupPairs (C D : Type*) [Category* C] [Category* D] :
    (C × D) × (C × D) ⥤ (C × C) × (D × D) :=
  ((CategoryTheory.Prod.fst C D).prod (CategoryTheory.Prod.fst C D)).prod' ((CategoryTheory.Prod.snd C D).prod (CategoryTheory.Prod.snd C D))

/-- Multiplication on two exterior pairs, in the original order (X,Y), (X′,Y′). -/
def multiplicationOnPairsIso :
    groupPairs C D ⋙ (S.tensor.obj.prod T.tensor.obj ⋙ U.tensor.obj) ⋙
        (S.factorwiseMultiplication T U V).obj ≅
      groupPairs C D ⋙ (MonoidalCategory.tensor C).prod (MonoidalCategory.tensor D) ⋙
        V.tensor.obj :=
  Functor.isoWhiskerLeft (groupPairs C D) (S.factorwiseMultiplicationIso T U V)

end DeligneTensorProduct
end CatLib
