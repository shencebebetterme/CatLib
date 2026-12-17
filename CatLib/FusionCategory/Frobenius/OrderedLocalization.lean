/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:16:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrderedChains
public import CatLib.FusionCategory.Frobenius.ColumnBaseChange

/-! # Localization at the coefficient slot

Localization commutes with the direct sums of ordered tail degrees.
Over the degree-one locus each summand identifies with the free module
on invariant tensors with a single copy of the generator in the coefficient
slot. Here the remaining slots retain their original degrees.

The comparison and its first boundary commute after localization, and
degree-zero homology is the localized degree-zero homology module.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Ordered
open CategoryTheory MonoidalCategory BraidCoinvariants
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) {I : Type*} [DecidableEq I] (Y : I → C)
    (S : Submonoid (InvariantAlgebra X))

local notation "R" => InvariantAlgebra X
local notation "M" => ColumnModule X
local notation "L" => Localization S

/-- Localizing ordered chains amounts to scalar extension on each
column module, independently at each tail degree tuple. -/
def localColumns :
    LocalizedModule S (Chains X Y) ≃ₗ[L] DirectSum I fun i => L ⊗[R] M (ᘁ(Y i)) :=
  (LocalizedModule.equivTensorProduct S (Chains X Y)).trans
    (TensorProduct.directSumRight R L L (fun i => M (ᘁ(Y i))))

theorem localColumns_mk (i : I) (f : M (ᘁ(Y i))) (s : S) :
    localColumns X Y S (LocalizedModule.mk
      (DirectSum.of (fun j => M (ᘁ(Y j))) i f) s) =
      DirectSum.of (fun j => L ⊗[R] M (ᘁ(Y j))) i (Localization.mk 1 s ⊗ₜ[R] f) := by
  rw [localColumns, LinearEquiv.trans_apply, LocalizedModule.equivTensorProduct_apply_mk,
    ← DirectSum.lof_eq_of R, TensorProduct.directSumRight_tmul_lof, DirectSum.lof_eq_of]

section Arbitrary
variable (K : Type*) [CommRing K] [Algebra (InvariantAlgebra X) K] [Algebra ℂ K]
    [IsScalarTower ℂ (InvariantAlgebra X) K]

def baseBlock (U : C) (h : BaseColumns.GeneratedFreely X K) :
    K ⊗[R] M (ᘁU) ≃ₗ[K] K ⊗[ℂ] (𝟙_ C ⟶ X ⊗ U) :=
  (LinearEquiv.ofBijective (BaseColumns.comparison X K (ᘁU))
    (BaseColumns.comparison_bijective X K h _)).symm.trans
    (LinearEquiv.baseChange ℂ K _ _ (closeLast X U))

theorem baseBlock_generator (U : C) (h : BaseColumns.GeneratedFreely X K)
    (a : K) (f : (ᘁU : C) ⟶ X) :
    baseBlock X K U h (a ⊗ₜ[R] generatorColumn X (ᘁU) f) =
      a ⊗ₜ[ℂ] closeLast X U f := by
  rw [baseBlock, LinearEquiv.trans_apply, ← BaseColumns.comparison_tmul X K a f,
    LinearEquiv.ofBijective_symm_apply_apply, LinearEquiv.baseChange_tmul]

/-- The degree-one identification for the first slot in every homological degree. -/
def baseInvariants (h : BaseColumns.GeneratedFreely X K) :
    K ⊗[R] Chains X Y ≃ₗ[K] DirectSum I fun i => K ⊗[ℂ] (𝟙_ C ⟶ X ⊗ Y i) :=
  (TensorProduct.directSumRight R K K (fun i => M (ᘁ(Y i)))).trans
    (DirectSum.congrLinearEquiv fun i => baseBlock X K (Y i) h)

end Arbitrary

def localInvariants (h : BaseColumns.GeneratedFreely X L) :
    LocalizedModule S (Chains X Y) ≃ₗ[L] DirectSum I fun i => L ⊗[ℂ] (𝟙_ C ⟶ X ⊗ Y i) :=
  (LocalizedModule.equivTensorProduct S _).trans (baseInvariants X Y L h)

private theorem localized_comp_zero {A E F H : Type*} [CommRing A]
    [AddCommGroup E] [AddCommGroup F] [AddCommGroup H] [Module A E] [Module A F] [Module A H]
    (s : Submonoid A) (f : F →ₗ[A] H) (g : E →ₗ[A] F) (h : f.comp g = 0) :
    (LocalizedModule.map s f).comp (LocalizedModule.map s g) = 0 := by
  apply LinearMap.ext
  intro x
  induction x with | _ y a
  rw [LinearMap.comp_apply, LocalizedModule.map_mk, LocalizedModule.map_mk,
    ← LinearMap.comp_apply, h, LinearMap.zero_apply]
  simp

def localizedRangeQuotient {A E F : Type*} [CommRing A]
    [AddCommGroup E] [AddCommGroup F] [Module A E] [Module A F]
    (s : Submonoid A) (f : E →ₗ[A] F) :
    (LocalizedModule s F ⧸ (LocalizedModule.map s f).range) ≃ₗ[Localization s]
      LocalizedModule s (F ⧸ f.range) :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.localized'_range_eq_range_localizedMap (Localization s) s
    (LocalizedModule.mkLinearMap s E) (LocalizedModule.mkLinearMap s F) f).symm).trans
    (localizedQuotientEquiv s f.range)

variable (p : PivotalStructure C)

theorem localized_boundaryOne_compareOne :
    (LocalizedModule.map S (boundaryOne X p)).comp (LocalizedModule.map S (compareOne X)) = 0 :=
  localized_comp_zero S _ _ (boundaryOne_compareOne X p)

theorem localized_compareZero_surjective :
    Function.Surjective (LocalizedModule.map S (compareZero X p)) :=
  LocalizedModule.map_surjective S _ (compareZero_surjective X p)

def localizedH₀ :
    (LocalizedModule S (C₀ X) ⧸ (LocalizedModule.map S (boundaryOne X p)).range) ≃ₗ[L]
      LocalizedModule S (H₀ X p) :=
  localizedRangeQuotient S (boundaryOne X p)

end CatLib.Frobenius.Ordered
