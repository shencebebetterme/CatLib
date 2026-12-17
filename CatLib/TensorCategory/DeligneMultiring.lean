/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:40:23 +08:00
-/
module

public import CatLib.TensorCategory.DeligneMonoidal
public import CatLib.CategoryTheory.Abelian.DeligneBilinearExact
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! # The multiring and ring structures on a Deligne product

EGNO Proposition 4.6.1. Exactness of each slice is first checked on
exterior objects. The Hom formula identifies the endomorphism space of
the product unit with the tensor product of the original endomorphism
spaces. Only the first factor needs to split.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
universe v l

namespace MultiringCategory
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

include k

theorem tensorLeft_lex (X : C) : PreservesFiniteLimits (tensorLeft X) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr fun S h =>
    ⟨(exact_left (k := k) X S h).exact, (exact_left (k := k) X S h).mono_f⟩

theorem tensorRight_lex (Y : C) : PreservesFiniteLimits (tensorRight Y) :=
  (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono _).mpr fun S h =>
    ⟨(exact_right (k := k) Y S h).exact, (exact_right (k := k) Y S h).mono_f⟩

end MultiringCategory

namespace DeligneTensorProduct
variable {k : Type l} [Field k]
    {C D : Type*} [Category.{v} C] [Category.{v} D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type (max (v+1) l)} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D P)
    [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalCategory D] [MonoidalPreadditive D]


local notation "J" => T.tensor.obj
local notation "M" => T.multiplication

section Exactness
variable [MultiringCategory k C] [MultiringCategory k D] [LocallyFinite k P] (c : IsSplit k C)

include c in
private theorem lex_of_exterior (F : C ⥤ C) (G : D ⥤ D)
    [PreservesFiniteLimits F] [PreservesFiniteLimits G] (H : P ⥤ P) (h : rightExactLinear k P P H)
    (e : (J) ⋙ H ≅ F.prod G ⋙ J) : PreservesFiniteLimits H := by
  let : PreservesFiniteColimits H := h.1
  let : H.Additive := Functor.additive_of_preservesBinaryBiproducts _
  apply T.preservesFiniteLimits_of_biexact c H
  · intro Y
    let := T.exterior_biexact.1 (G.obj Y)
    let i : F ⋙ Prod.sectL C (G.obj Y) ⋙ J ≅ Prod.sectL C Y ⋙ F.prod G ⋙ J :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro X X' f
        change (J).map (F.map f ×ₘ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ (J).map (F.map f ×ₘ G.map (𝟙 Y))
        rw [G.map_id, Category.comp_id, Category.id_comp])
    exact preservesFiniteLimits_of_natIso (i ≪≫ Functor.isoWhiskerLeft _ e.symm)
  · intro X
    let := T.exterior_biexact.2 (F.obj X)
    let i : G ⋙ Prod.sectR (F.obj X) D ⋙ J ≅ Prod.sectR X D ⋙ F.prod G ⋙ J :=
      NatIso.ofComponents (fun _ => Iso.refl _) (by
        intro Y Y' g
        change (J).map (𝟙 _ ×ₘ G.map g) ≫ 𝟙 _ = 𝟙 _ ≫ (J).map (F.map (𝟙 X) ×ₘ G.map g)
        rw [F.map_id, Category.comp_id, Category.id_comp])
    exact preservesFiniteLimits_of_natIso (i ≪≫ Functor.isoWhiskerLeft _ e.symm)

include c in
theorem multiplication_left_pure (x : C × D) :
    PreservesFiniteLimits ((M).obj ((J).obj x)) := by
  let := MultiringCategory.tensorLeft_lex k x.1
  let := MultiringCategory.tensorLeft_lex k x.2
  exact T.lex_of_exterior c (tensorLeft x.1) (tensorLeft x.2) _
    (T.multiplication_bilinear.1 _) (T.multiplicationIso.app x)

include c in
theorem multiplication_right_pure (y : C × D) :
    PreservesFiniteLimits ((M).flip.obj ((J).obj y)) := by
  let := MultiringCategory.tensorRight_lex k y.1
  let := MultiringCategory.tensorRight_lex k y.2
  exact T.lex_of_exterior c (tensorRight y.1) (tensorRight y.2) _
    (T.multiplication_bilinear.2 _) (((flipFunctor _ _ _).mapIso T.multiplicationIso).app y)

include c in
/-- EGNO 4.6.1. The tensor product on C ⊠ D is linear and exact separately. -/
theorem productMultiring :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    MultiringCategory k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productMonoidalLinear
  have h := T.multiplication_bilinear
  constructor
  · intro X S hs
    let : PreservesFiniteColimits (tensorLeft X) := (h.1 X).1
    let : PreservesFiniteLimits (tensorLeft X) :=
      T.exact_of_exterior_slices c (M) h (T.multiplication_left_pure c) (T.multiplication_right_pure c) X
    have := hs.mono_f
    have := hs.epi_g
    exact hs.map _
  · intro Y S hs
    let : PreservesFiniteColimits (tensorRight Y) := (h.2 Y).1
    let : PreservesFiniteLimits (tensorRight Y) :=
      T.exact_of_exterior_slices c (M).flip ⟨h.2,h.1⟩ (T.multiplication_right_pure c)
        (T.multiplication_left_pure c) Y
    have := hs.mono_f
    have := hs.epi_g
    exact hs.map _

end Exactness

private theorem unit_rank (K : Type*) [Category* K] [Abelian K] [Linear k K]
    [MonoidalCategory K] [MonoidalPreadditive K] [RingCategory k K] :
    Module.finrank k (𝟙_ K ⟶ 𝟙_ K) = 1 :=
  (End.linearEquiv (R := k) (X := 𝟙_ K)).finrank_eq.symm.trans
    (Module.finrank_of_bijective_algebraMap (RingCategory.unit_scalars (k := k) (C := K)))

/-- The exterior unit has scalar endomorphisms when the two factor units do. -/
theorem productUnit_scalars [RingCategory k C] [RingCategory k D] :
    Function.Bijective (algebraMap k (End T.productUnit)) := by
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
  rw [(End.linearEquiv (R := k) (X := T.productUnit)).finrank_eq]
  change Module.finrank k ((J).obj (𝟙_ C, 𝟙_ D) ⟶ (J).obj (𝟙_ C, 𝟙_ D)) = 1
  rw [← (T.exteriorHomEquiv (𝟙_ C) (𝟙_ C) (𝟙_ D) (𝟙_ D)).finrank_eq,
    Module.finrank_tensorProduct, unit_rank, unit_rank, one_mul]

/-- EGNO 4.6.1. Deligne products of ring categories are ring categories. -/
theorem productRing [LocallyFinite k P] [RingCategory k C] [RingCategory k D] (c : IsSplit k C) :
    letI := T.productMonoidal
    letI := T.productMonoidalPreadditive
    RingCategory k P := by
  let := T.productMonoidal
  let := T.productMonoidalPreadditive
  let := T.productMultiring c
  exact ⟨T.productUnit_scalars⟩

end DeligneTensorProduct
end CatLib
