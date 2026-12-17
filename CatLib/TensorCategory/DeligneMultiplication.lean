/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:29:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DelignePairLift
public import CatLib.TensorCategory.DeligneTensorLift
public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-! # The tensor bifunctor on a Deligne product (EGNO 4.6.1)

On pairs of exterior products the bifunctor is given by the two original
tensor products, taken componentwise. Extend twice, so the multiplication
and both unit constraints act on every object of the Deligne product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Functor Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v

namespace MultiringCategory
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]

theorem tensorLeft_rex (X : C) : rightExactLinear k C C (tensorLeft X) := by
  refine ⟨?_, inferInstance⟩
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
  exact fun S h => ⟨(exact_left (k := k) X S h).exact, (exact_left (k := k) X S h).epi_g⟩

theorem tensorRight_rex (Y : C) : rightExactLinear k C C (tensorRight Y) := by
  refine ⟨?_, inferInstance⟩
  apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).mpr
  exact fun S h => ⟨(exact_right (k := k) Y S h).exact, (exact_right (k := k) Y S h).epi_g⟩

end MultiringCategory

namespace DeligneTensorProduct
variable {k : Type*} [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{v,u} k C D P)

local notation "J" => T.tensor.obj
local notation "rex" => rightExactLinear k P P

/-- The extension of an isomorphism, with a component formula on exterior objects. -/
def extendIso {F G : P ⥤ P} (hF : rex F) (hG : rex G) (a : (J) ⋙ F ≅ (J) ⋙ G) :
    F ≅ G where
  hom := T.extendHom hF hG a.hom
  inv := T.extendHom hG hF a.inv
  hom_inv_id := T.hom_ext hF hF (fun _ => by simp)
  inv_hom_id := T.hom_ext hG hG (fun _ => by simp)

variable [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C]
    [MonoidalCategory D] [MonoidalPreadditive D] [MultiringCategory k D]

theorem pureTensor_left (X : C × D) :
    rightExactBilinear k C D P ((curriedTensorPost (J)).obj X) :=
  (T.tensor.precompose ⟨tensorLeft X.1, MultiringCategory.tensorLeft_rex k X.1⟩
    ⟨tensorLeft X.2, MultiringCategory.tensorLeft_rex k X.2⟩).property

theorem pureTensor_right (Y : C × D) :
    rightExactBilinear k C D P ((curriedTensorPost (J)).flip.obj Y) :=
  (T.tensor.precompose ⟨tensorRight Y.1, MultiringCategory.tensorRight_rex k Y.1⟩
    ⟨tensorRight Y.2, MultiringCategory.tensorRight_rex k Y.2⟩).property

/-- Multiplication in the product, as a curried bifunctor. -/
def multiplication : P ⥤ P ⥤ P :=
  T.liftPair (curriedTensorPost (J)) T.pureTensor_left T.pureTensor_right

theorem multiplication_bilinear : IsRightExactBilinear (k := k) T.multiplication :=
  T.liftPair_bilinear (curriedTensorPost (J)) T.pureTensor_left T.pureTensor_right

/-- The comparison with the factorwise tensor product, natural in both pairs. -/
def multiplicationIso : T.restrict₂ T.multiplication ≅ curriedTensorPost (J) :=
  T.liftPairIso (curriedTensorPost (J)) T.pureTensor_left T.pureTensor_right

/-- The tensor unit is the exterior product of the tensor units. -/
abbrev productUnit : P := (J).obj (𝟙_ (C × D))

/-- The left unit constraint induced by the original left unitors. -/
def productLeftUnitor : T.multiplication.obj T.productUnit ≅ 𝟭 P :=
  T.extendIso (T.multiplication_bilinear.1 _) ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 P)),
    inferInstance⟩ (T.multiplicationIso.app (𝟙_ (C × D)) ≪≫
      isoWhiskerRight (leftUnitorNatIso (C × D)) (J))

/-- The right unit constraint induced by the original right unitors. -/
def productRightUnitor : T.multiplication.flip.obj T.productUnit ≅ 𝟭 P :=
  T.extendIso (T.multiplication_bilinear.2 _) ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 P)),
    inferInstance⟩ (((flipFunctor _ _ _).mapIso T.multiplicationIso).app (𝟙_ (C × D)) ≪≫
      isoWhiskerRight (rightUnitorNatIso (C × D)) (J))

@[reassoc] theorem productLeftUnitor_hom (X : C × D) :
    T.productLeftUnitor.hom.app ((J).obj X) =
      (T.multiplicationIso.hom.app (𝟙_ _)).app X ≫ (J).map (λ_ X).hom :=
  T.extendHom_app _ _ _ X

@[reassoc] theorem productRightUnitor_hom (X : C × D) :
    T.productRightUnitor.hom.app ((J).obj X) =
      (T.multiplicationIso.hom.app X).app (𝟙_ _) ≫ (J).map (ρ_ X).hom :=
  T.extendHom_app _ _ _ X

end DeligneTensorProduct
end CatLib
