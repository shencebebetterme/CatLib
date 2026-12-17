/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:17:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointExact

/-! # Exactness after clearing one more denominator

A locally zero differential can be killed before using the contraction.
The denominator in the contraction need only be common to a single cycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Hochschild
open scoped IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem localized_exact_of_lift {R L M N : Type*} [CommRing R] [AddCommGroup L]
    [AddCommGroup M] [AddCommGroup N] [Module R L] [Module R M] [Module R N]
    (S : Submonoid R) (f : L →ₗ[R] M) (g : M →ₗ[R] N) (hfg : ∀ x, g (f x) = 0)
    (h : ∀ x, g x = 0 → ∃ (s : S) (y : L), f y = s.val • x) :
    Function.Exact (LocalizedModule.map S f) (LocalizedModule.map S g) := by
  intro x
  constructor
  · induction x using LocalizedModule.induction_on with
    | h x t =>
      intro hx
      rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk t, LocalizedModule.mk_eq] at hx
      obtain ⟨a,ha⟩ := hx
      rw [smul_zero, smul_zero, ← mul_smul] at ha
      obtain ⟨s,y,hy⟩ := h ((a*t).val • x) (by rw [map_smul]; exact ha)
      refine ⟨LocalizedModule.mk y (s * (a*t*t)), ?_⟩
      rw [LocalizedModule.map_mk, hy]
      exact (LocalizedModule.mk_cancel_common_left s _ _).trans
        (LocalizedModule.mk_cancel_common_left (a*t) t x)
  · rintro ⟨y,rfl⟩
    induction y using LocalizedModule.induction_on with
    | h y t => rw [LocalizedModule.map_mk, LocalizedModule.map_mk, hfg, LocalizedModule.zero_mk]

namespace BraidCoinvariants.IndAlgebra
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C)
local notation "B" => total X
local notation "R" => InvariantAlgebra X
local notation "J" => Ind.yoneda (C := C)
local notation "D" => Bimod (Mon.mk (total X)) (Mon.mk (total X))
attribute [local instance] tensorLeft_isLeftAdjoint_ind tensorRight_isLeftAdjoint_ind bimodAbelian

theorem exactAtPoints_of_scaled (S : Submonoid R) {A M N : D}
    (f : A ⟶ M) (g : M ⟶ N) (hfg : f ≫ g = 0)
    (h : ∀ (U : C) (x : (J).obj U ⟶ M.X), x ≫ g.hom = 0 →
      ∃ (s : S) (y : (J).obj U ⟶ A.X), y ≫ f.hom = x ≫ Invariant.left B M (scalarPoint X s.val)) :
    ExactAtPoints X S f g := by
  intro U
  apply localized_exact_of_lift S _ _ _ (h U)
  intro x
  change ((show (J).obj U ⟶ A.X from x) ≫ f.hom) ≫ g.hom = 0
  rw [Category.assoc, show f.hom ≫ g.hom = 0 from congrArg Bimod.Hom.hom hfg, comp_zero]

end BraidCoinvariants.IndAlgebra
end CatLib.Frobenius
