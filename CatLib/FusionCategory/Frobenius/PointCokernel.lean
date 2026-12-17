/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:11:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointExact
public import Mathlib.Algebra.Module.LocalizedModule.Exact

/-! # Exact sequences on localized finite points

The free bimodule on a finite point is projective, so its Hom functor
takes a categorical exact pair to an exact pair of modules. In particular,
the augmentation onto the degree-zero cokernel always passes the local test.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants.IndAlgebra
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind bimodAbelian

theorem exact_pointMap (T : ShortComplex D) (h : T.Exact) (U : C) :
    Function.Exact (pointMap X U T.f) (pointMap X U T.g) := by
  let := ind_free_projective B ((J).obj U)
  let e := fun M : D => freeBimodHomEquiv B ((J).obj U) M
  have zero (M : D) : e M 0 = 0 := comp_zero (f := freeBimodUnit B ((J).obj U)) (Z := M.X)
  intro z
  obtain ⟨x,rfl⟩ := (e T.X₂).surjective z
  constructor
  · intro hx
    have hx' : x ≫ T.g = 0 := by
      apply (e T.X₃).injective
      rw [zero]
      exact (freeBimodHomEquiv_natural _ _ _ _ _ _).trans hx
    refine ⟨e T.X₁ (h.liftFromProjective x hx'), ?_⟩
    exact (freeBimodHomEquiv_natural _ _ _ _ _ _).symm.trans
      (congrArg (e T.X₂) (h.liftFromProjective_comp x hx'))
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := (e T.X₁).surjective y
    have hx : w ≫ T.f = x := (e T.X₂).injective
      ((freeBimodHomEquiv_natural _ _ _ _ _ _).trans hy)
    rw [← hx]
    refine (freeBimodHomEquiv_natural B ((J).obj U) T.X₂ T.X₃ T.g (w ≫ T.f)).symm.trans ?_
    rw [Category.assoc, T.zero, comp_zero]
    exact zero _

theorem exactAtPoints_of_exact (S : Submonoid R) (T : ShortComplex D) (h : T.Exact) :
    ExactAtPoints X S T.f T.g :=
  fun U => LocalizedModule.map_exact S _ _ (exact_pointMap X T h U)

theorem exactAtPoints_cokernel (S : Submonoid R) {M N : D} (f : M ⟶ N) :
    ExactAtPoints X S f (cokernel.π f) :=
  exactAtPoints_of_exact X S (ShortComplex.cokernelSequence f)
    (ShortComplex.cokernelSequence_exact f)

end CatLib.Frobenius.BraidCoinvariants.IndAlgebra
