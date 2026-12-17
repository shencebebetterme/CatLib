/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 09:52:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndexSpectrum
public import CatLib.FusionCategory.Frobenius.LocalInternalEnd
public import CatLib.FusionCategory.Frobenius.ConnectedQuotient
public import CatLib.FusionCategory.Dimension.AlgebraModules
public import CatLib.FusionCategory.ModuleIndecomposable
public import CatLib.TwoCategory.ChangeAlgebra

/-! # The restriction matrix of an algebra morphism

For algebras with simple regular modules, the carrier FP dimensions give
a pair of positive singular vectors up to normalization. Compute the
transpose by decomposing the free modules and using internal Homs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Matrix CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter RightModules
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

namespace RestrictionIndex
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {A B : C} [MonObj A] [MonObj B]

theorem pos (A : C) [MonObj A] [Simple (regular A)] : 0 < fusionFPDim ℂ A := by
  apply fusionFPDim_pos_of_nonzero
  intro z
  apply id_nonzero (regular A)
  apply (rightModuleMonad A).forget.map_injective
  rw [(rightModuleMonad A).forget.map_id, (rightModuleMonad A).forget.map_zero]
  exact (IsZero.iff_id_eq_zero A).mp z

section
variable [Fintype (SimpleClass C)]

def weight (X Y : RightModules B) : ℝ :=
  ∑ u : SimpleClass C, (Module.finrank ℂ (u.rep ⊙ₗ X ⟶ Y) : ℝ) * fusionFPDim ℂ u.rep

theorem weight_regular (Y : RightModules B) :
    weight (regular B) Y = fusionFPDim ℂ Y.A := by
  rw [fusionFPDim_sum_simples]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact congrArg (fun n : ℕ => (n : ℝ) * fusionFPDim ℂ u.rep)
    (LinearAdjunction.homEquiv ℂ (rightModuleMonad B).adj u.rep Y).finrank_eq.symm

/-- The regular free-module adjunction determines the scale in the internal
Hom formula, with no pivotal structure. -/
theorem weight_eq [Simple (regular B)] (X Y : RightModules B) :
    weight X Y = fusionFPDim ℂ X.A / fusionFPDim ℂ B * fusionFPDim ℂ Y.A := by
  let := finiteAbelian_of_preservesFiniteColimits ℂ B
  let := SimpleClass.fintype ℂ (RightModules B)
  let : Nonempty (SimpleClass (RightModules B)) := ⟨SimpleClass.of (regular B)⟩
  have ss := semisimple_of_simple_regular ℂ B
  have irr := indecomposable_of_simple_regular B ss inferInstance
  obtain ⟨d, ⟨hd, norm⟩, _⟩ := existsUnique_moduleFPDimension ℂ irr ss
  have w (U V : RightModules B) : weight U V = d U * d V := by
    rw [← Local.internalHom_fpDim hd irr ss norm (fun Z =>
      ModuleInternalHom.fusionWitness (C := C) ℂ U Z) V, fusionFPDim_sum_simples]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [(ModuleInternalHom.actingHomLinearEquiv ℂ
      (ModuleInternalHom.fusionWitness (C := C) ℂ U V) u.rep).finrank_eq]
  have e (U : RightModules B) : fusionFPDim ℂ U.A = d (regular B) * d U :=
    (weight_regular U).symm.trans (w _ _)
  have nz := (pos B).ne'
  rw [w, div_mul_eq_mul_div, eq_div_iff nz, e X, e Y,
    show fusionFPDim ℂ B = _ from e (regular B)]
  ring

variable (f : B ⟶ A) [IsMonHom f]
local notation "F" => restrictScalars f

theorem transpose [Fintype (SimpleClass (RightModules A))] [Simple (regular A)]
    (Y : RightModules B) :
    (∑ i : SimpleClass (RightModules A),
      (Module.finrank ℂ ((F).obj i.rep ⟶ Y) : ℝ) * fusionFPDim ℂ i.rep.A) =
      weight ((F).obj (regular A)) Y := by
  let : (F).Additive := ⟨by intros; apply Monad.Algebra.Hom.ext; rfl⟩
  let m (X : RightModules A) : ℝ := Module.finrank ℂ ((F).obj X ⟶ Y)
  have add {X : RightModules A} {n : ℕ} {V : Fin n → RightModules A} (e : X ≅ ⨁ V) :
      m X = ∑ j, m (V j) := by
    let a := (F).mapIso e ≪≫ (F).mapBiproduct V
    dsimp only [m]
    rw [((Linear.homCongr ℂ a (Iso.refl _)).trans (homFromBiproductLinearEquiv ℂ _ _)).finrank_eq,
      Module.finrank_pi_fintype, Nat.cast_sum]
    rfl
  conv_lhs =>
    enter [2, i]
    rw [← weight_regular i.rep, weight, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e := Local.sum_of_additive (d := m) (semisimple_of_simple_regular ℂ A) add
    (u.rep ⊙ₗ regular A)
  rw [(Linear.homCongr ℂ (restrictScalarsLineator f u.rep (regular A)) (Iso.refl Y)).finrank_eq]
  change _ = m _ * _
  rw [← e, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by dsimp only [m]; ring

end

/-- Integrality and the conjugate bounds of Theorem 12.1. In fact any algebra
map suffices, and it is enough for both regular right modules to be simple. -/
theorem spectrum (f : B ⟶ A) [IsMonHom f] [Simple (regular A)] [Simple (regular B)] :
    IndexSpectrum (fusionFPDim ℂ A / fusionFPDim ℂ B) := by
  let := SimpleClass.fintype ℂ C
  let := finiteAbelian_of_preservesFiniteColimits ℂ A
  let := finiteAbelian_of_preservesFiniteColimits ℂ B
  let := SimpleClass.fintype ℂ (RightModules A)
  let := SimpleClass.fintype ℂ (RightModules B)
  let : Nonempty (SimpleClass (RightModules A)) := ⟨SimpleClass.of (regular A)⟩
  let M : Matrix (SimpleClass (RightModules A)) (SimpleClass (RightModules B)) ℤ :=
    fun i j => Module.finrank ℂ ((restrictScalars f).obj i.rep ⟶ j.rep)
  let R := M.map (Int.castRingHom ℝ)
  let v (i : SimpleClass (RightModules A)) := fusionFPDim ℂ i.rep.A
  let w (j : SimpleClass (RightModules B)) := fusionFPDim ℂ j.rep.A
  let q := fusionFPDim ℂ A / fusionFPDim ℂ B
  have forward : R *ᵥ w = v := by
    funext i
    simpa only [R, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom,
      Int.cast_natCast, w] using!
      Local.dim_sum (carrier_isModuleFPDimension ℂ B) (semisimple_of_simple_regular ℂ B)
        ((restrictScalars f).obj i.rep)
  have backward : Rᵀ *ᵥ v = q • w := by
    funext j
    simpa only [R, M, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.transpose_apply,
      Int.coe_castRingHom, Int.cast_natCast, v, Pi.smul_apply, smul_eq_mul] using!
      (transpose f j.rep).trans (weight_eq _ _)
  refine IndexSpectrum.of_gram M (fun i j => Int.natCast_nonneg _)
    (div_pos (pos A) (pos B)) (v := v) (carrier_isModuleFPDimension ℂ A).simple_pos ?_
  change R *ᵥ (Rᵀ *ᵥ v) = q • v
  rw [backward, Matrix.mulVec_smul, forward]

end RestrictionIndex
end CatLib.Frobenius
