/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:37:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedDuality
public import CatLib.TensorCategory.Module.RelativeDelignePairs
public import Mathlib.CategoryTheory.Abelian.Subcategory

/-! # A relative Deligne product from multiplication in a rigid category

Consider multiplication `M × N ⥤ P` on full subcategories of `C`, balanced over
`D ⊆ C`. If `pᘁ ⊗ m ∈ D` for `p,m ∈ M`, rigid adjunction accounts for every map
between products. When every object of `P` is projective and a retract of such
a product, multiplication realizes `M ⊠_D N`. This includes multiplication of
homogeneous components in a faithful grading, as in ENO, *Fusion categories
and homotopy theory*, Theorem 6.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.RestrictedTensor
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe vT uT
variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [RightRigidCategory C] [Abelian C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (D M N P : ObjectProperty C) [D.IsMonoidal] [RightStable D M]
    [LeftStable D N]
    [M.ContainsZero] [M.IsClosedUnderKernels] [M.IsClosedUnderCokernels] [M.IsClosedUnderFiniteProducts]
    [N.ContainsZero] [N.IsClosedUnderKernels] [N.IsClosedUnderCokernels] [N.IsClosedUnderFiniteProducts]
    [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels] [P.IsClosedUnderFiniteProducts]
    (mul : ∀ {X Y}, M X → N Y → P (X ⊗ Y))
    (dual : ∀ p m : M.FullSubcategory, D (p.objᘁ ⊗ m.obj))
local notation "T" => balanced D M N P mul

/-- A balanced functor on the two factors determines a linear map on every Hom
space `Hom(m ⊗ n, p ⊗ q)` by bending the output leg `p`. -/
def pairMaps {E : Type*} [Category* E] [Abelian E] [Linear k E]
    (B : RightExactBalancedFunctor D.FullSubcategory M.FullSubcategory N.FullSubcategory E k) :
    BalancedBifunctor.PairMaps k (T) B.obj := by
  letI (p : M.FullSubcategory) : (Prod.sectR p N.FullSubcategory ⋙ B.obj.toFunctor).Additive :=
    rightExactFunctor_le_additiveFunctor _ _ _ (B.property.2 p).1
  letI (p : M.FullSubcategory) : (Prod.sectR p N.FullSubcategory ⋙ B.obj.toFunctor).Linear k :=
    (B.property.2 p).2
  exact {
    map := fun x y =>
      { toFun := fun a => mapPair dual B.obj x.1 x.2 y.1 y.2 a.hom
        map_add' := fun f g =>
          (mapPairLinear dual B.obj k x.1 x.2 y.1 y.2).map_add f.hom g.hom
        map_smul' := fun r f =>
          (mapPairLinear dual B.obj k x.1 x.2 y.1 y.2).map_smul r f.hom }
    map_comp := fun f g => mapPair_comp (mul := mul) dual B.obj f g
    map_pure := fun f => mapPair_pure (mul := mul) dual B.obj f.1 f.2
    map_balance := fun m x n => mapPair_balance (mul := mul) dual B.obj m x n }

variable [∀ X : P.FullSubcategory, Projective X]
/-- Multiplication is universal for balanced right exact linear bifunctors and
their balanced natural transformations. -/
def relativeProduct
    (he : rightExactBilinear k M.FullSubcategory N.FullSubcategory P.FullSubcategory
      (balanced D M N P mul).toFunctor)
    (dense : ∀ W : P.FullSubcategory, ∃ z : M.FullSubcategory × N.FullSubcategory,
      Nonempty (Retract W ((balanced D M N P mul).toFunctor.obj z))) :
    RelativeDeligneTensorProduct.{vT,uT} (C := D.FullSubcategory) (M := M.FullSubcategory)
      (N := N.FullSubcategory) (P := P.FullSubcategory) k := by
    let R : RightExactBalancedFunctor D.FullSubcategory M.FullSubcategory N.FullSubcategory
      P.FullSubcategory k := ⟨balanced D M N P mul,he⟩
    refine RelativeDeligneTensorProduct.ofPairMaps R dense ?_ ?_
    · intro E c h l B
      exact ⟨pairMaps k D M N P mul dual B⟩
    · intro E c h l F G α x y a
      exact naturality_pair (mul := mul) dual α a

/-- With both outer actions inherited from `C`, the product equivalence respects
these actions, their interchange and the middle balancing. -/
def bimoduleProduct
    (he : rightExactBilinear k M.FullSubcategory N.FullSubcategory P.FullSubcategory
      (balanced D M N P mul).toFunctor)
    (dense : ∀ W : P.FullSubcategory, ∃ z : M.FullSubcategory × N.FullSubcategory,
      Nonempty (Retract W ((balanced D M N P mul).toFunctor.obj z)))
    [LeftStable D M] [RightStable D N] [LeftStable D P] [RightStable D P] :
    BimoduleTensorProduct.{vT,uT} k D.FullSubcategory D.FullSubcategory D.FullSubcategory
      M.FullSubcategory N.FullSubcategory P.FullSubcategory where
  toRelativeDeligneTensorProduct := relativeProduct k D M N P mul dual he dense
  outer := outer D M N P mul

end CatLib.RestrictedTensor
