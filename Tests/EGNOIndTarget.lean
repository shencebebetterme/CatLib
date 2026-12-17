/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:18:08 +08:00
-/
import CatLib.FusionCategory.Symmetric.IndTarget

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib
open scoped CatLib.IndTensor
attribute [local instance] Abelian.hasFiniteBiproducts
universe u w
variable (k : Type w) [Field k] [CharZero k] {A : Type u} [SmallCategory A]
    [Abelian A] [Linear k A] [MonoidalCategory A] [RigidCategory A]
    [MonoidalPreadditive A] [IsTensorCategory k A] [SymmetricCategory A]

example : SymmetricCategory (Ind A) := inferInstance
example : MonoidalClosed (Ind A) := inferInstance
example : MonoidalLinear k (Ind A) := inferInstance
example : (Ind.yoneda (C := A)).Braided := inferInstance
example : (Ind.yoneda (C := A)).Linear k := inferInstance

example [IsAlgClosed k] (growth : HasSubexponentialGrowth A) {ι τ : Type*}
    [Finite ι] [Finite τ] (S : ι → ShortComplex A)
    (hs : ∀ i, (S i).ShortExact) (X : τ → A) :
    ∃ (D : SplittingTarget.{u,u+1} k) (F : A ⥤ D.obj) (_ : F.Braided) (_ : F.Additive)
      (L : D.obj), Nonempty (OddLine L) ∧ IsTensorFunctor k F ∧
      (∀ i, Nonempty ((S i).map F).Splitting) ∧
      ∀ i, ∃ (m : ℕ) (p : Fin m → Bool),
        Nonempty (F.obj (X i) ≅ ⨁ fun j => if p j then L else 𝟙_ D.obj) :=
  SplittingTarget.finite_splitting_of_growth k S hs X growth

#print axioms IndTensor.points
#print axioms IndTensor.points_pre
#print axioms IndTensor.points_post
#print axioms IndTensor.hom_ext
#print axioms IndTensor.desc
#print axioms IndTensor.comp_desc
#print axioms IndTensor.compact
#print axioms IndTensor.leg
#print axioms IndTensor.leg_pre
#print axioms IndTensor.leg_post
#print axioms IndTensor.leg_id_isIso
#print axioms IndTensor.leg_ext
#print axioms IndTensor.legDesc
#print axioms IndTensor.leg_legDesc
#print axioms IndTensor.relativeHom
#print axioms IndTensor.RelativeHom.uncurry
#print axioms IndTensor.RelativeHom.curry
#print axioms IndTensor.RelativeHom.representable
#print axioms IndTensor.extend_leftAdjoint
#print axioms IndTensor.pair
#print axioms IndTensor.pair_id_isIso
#print axioms IndTensor.pair_pre
#print axioms IndTensor.pair_ext
#print axioms IndTensor.pairDesc
#print axioms IndTensor.pair_pairDesc
#print axioms IndTensor.factors_preservesFiniteColimits
#print axioms IndTensor.product_leftAdjoint
#print axioms IndTensor.push
#print axioms IndTensor.pair_push
#print axioms IndTensor.push_comp
#print axioms IndTensor.tensorL_isLeftAdjoint
#print axioms IndTensor.swap_natural
#print axioms IndTensor.swap_swap
#print axioms IndTensor.tensorR_isLeftAdjoint
#print axioms IndTensor.repLeft_ext
#print axioms IndTensor.repRight_ext
#print axioms IndTensor.repLeftDesc
#print axioms IndTensor.repRightDesc
#print axioms IndTensor.leftUnitIso
#print axioms IndTensor.rightUnitIso
#print axioms IndTensor.tripleLeft_ext
#print axioms IndTensor.tripleRight_ext
#print axioms IndTensor.assocIso
#print axioms IndTensor.four_ext
#print axioms IndTensor.pentagon_product
#print axioms IndTensor.triangle_product
#print axioms IndTensor.monoidal
#print axioms IndTensor.closed
#print axioms IndTensor.hexagon_product
#print axioms IndTensor.symmetric
#print axioms IndTensor.isIso_pair
#print axioms IndTensor.comparison
#print axioms IndTensor.yonedaMonoidal
#print axioms IndTensor.yonedaBraided
#print axioms IndTensor.scalarAction
#print axioms IndTensor.linear
#print axioms IndTensor.yonedaLinear
#print axioms IndTensor.preadditive
#print axioms IndTensor.monoidalLinear
#print axioms SplittingTarget.ind
#print axioms SplittingTarget.finite_splitting
#print axioms SplittingTarget.finite_splitting_of_growth
