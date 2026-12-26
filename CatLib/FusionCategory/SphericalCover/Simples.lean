/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The spherical cover of a fusion category is a fusion category; its simple objects and its rank.
-/
public import CatLib.TensorCategory.Center.Averaging.Induction
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.FusionCategory.SphericalCover.Basic
public import CatLib.FusionCategory.Dimension.SquaredNorm.Fusion
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.CategoryTheory.Monoidal.Transport
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
open CatLib
/-! # The spherical cover of a fusion category is a fusion category -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal

universe w v u

namespace CatLib.TensorCategory

namespace SphericalCover

section Normalize

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
variable {I : Type*} {X Y : I → C} [p : ∀ i, ExactPairing (X i) (Y i)]
  [q : ∀ i, ExactPairing (Y i) (X i)]

/-- Over an algebraically closed field, the second pairings of a frame with split duals, split
unit and nonzero dimensions can be rescaled so that the frame becomes normalised. -/
theorem exists_isNormalizedFrame_rescale (hX : SquaredNorm.IsFrame k X)
    (hY : ∀ i, HasScalarEnd k (Y i)) (h1 : HasScalarEnd k (𝟙_ C))
    (hr : ∀ i, rightTrace (X i) (Y i) (𝟙 (X i)) ≠ 0)
    (hl : ∀ i, leftTrace (X i) (Y i) (𝟙 (X i)) ≠ 0) :
    ∃ (c : I → k) (hc : ∀ i, c i ≠ 0) (d : I → k),
      @SquaredNorm.IsNormalizedFrame k _ C _ _ _ _ I X Y p
        (fun i => SquaredNorm.rescale (c i) (hc i) (Y i) (X i)) d := by
  have hdp : ∀ i, endScalar k (rightTrace (X i) (Y i) (𝟙 (X i))) ≠ 0 := fun i h0 =>
    hr i ((h1.coeff_eq_zero_iff _).mp h0)
  have hdm : ∀ i, endScalar k (leftTrace (X i) (Y i) (𝟙 (X i))) ≠ 0 := fun i h0 =>
    hl i ((h1.coeff_eq_zero_iff _).mp h0)
  have hsq : ∀ i, ∃ c : k, c ^ 2 = endScalar k (leftTrace (X i) (Y i) (𝟙 (X i))) /
      endScalar k (rightTrace (X i) (Y i) (𝟙 (X i))) := fun i =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose c hc using hsq
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h0
    have := hc i
    rw [h0, zero_pow (by norm_num)] at this
    exact div_ne_zero (hdm i) (hdp i) this.symm
  refine ⟨c, hc0, fun i => c i * endScalar k (rightTrace (X i) (Y i) (𝟙 (X i))), ?_⟩
  refine @SquaredNorm.IsNormalizedFrame.mk k _ C _ _ _ _ I X Y p
    (fun i => SquaredNorm.rescale (c i) (hc0 i) (Y i) (X i)) _ hX hY h1 ?_ ?_ ?_
  · intro i
    rw [SquaredNorm.rightTrace_rescale, mul_smul, ← h1.eq_smul]
  · intro i
    rw [SquaredNorm.leftTrace_rescale]
    conv_lhs => rw [h1.eq_smul (leftTrace (X i) (Y i) (𝟙 (X i))), smul_smul]
    congr 1
    have h2 := hc i
    have h3 := hdp i
    have h4 := hc0 i
    rw [eq_div_iff h3] at h2
    field_simp
    rw [← h2]
  · intro i
    exact mul_ne_zero (hc0 i) (hdp i)

end Normalize

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [AdmitsFusion k C]

/-- **A normalised frame of a fusion category.** In a fusion category over an algebraically
closed field, the representatives of the classes of simple objects, with their right duals,
carry second pairings for which they form a normalised frame. -/
theorem exists_isNormalizedFrame_out :
    ∃ (q : ∀ a : SimpleClass C, ExactPairing (a.repᘁ : C) a.rep) (d : SimpleClass C → k),
      @SquaredNorm.IsNormalizedFrame k _ C _ _ _ _ (SimpleClass C) (fun a => a.rep)
        (fun a => (a.repᘁ : C)) (fun _ => inferInstance) q d := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have h1 : HasScalarEnd k (𝟙_ C) := isSplit_unit k
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX f =>
    (isSplit_of_simple k X).exists_smul f
  have hX : SquaredNorm.IsFrame k (fun a : SimpleClass C => a.rep) := by
    refine ⟨fun a => isSplit_of_simple k a.rep, fun a b hab f => ?_⟩
    let _ := AdmitsLocallyFinite.toAbelian k C
    exact (SimpleClass.homOrthogonal_out.eq_zero hab f)
  have hY : ∀ a : SimpleClass C, HasScalarEnd k (a.repᘁ : C) := fun a =>
    have : Simple (a.repᘁ : C) := AdmitsMultitensor.simple_of_exactPairing k a.rep (a.repᘁ : C)
    isSplit_of_simple k (a.repᘁ : C)
  let ψ : ∀ a : SimpleClass C, a.rep ≅ ((a.repᘁ : C)ᘁ : C) := fun a =>
    (nonempty_iso_rightDual_rightDual k a.rep).some
  have hr : ∀ a : SimpleClass C, @rightTrace C _ _ a.rep (a.repᘁ : C) _
      (exactPairingCongrRight (ψ a)) (𝟙 a.rep) ≠ 0 := fun a =>
    @rightTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit a.rep (a.repᘁ : C) _ _
      (exactPairingCongrRight (ψ a))
  have hl : ∀ a : SimpleClass C, @leftTrace C _ _ a.rep (a.repᘁ : C) _
      (exactPairingCongrRight (ψ a)) (𝟙 a.rep) ≠ 0 := fun a =>
    @leftTrace_id_ne_zero_of_simple k _ C _ _ _ _ _ _ hsplit a.rep (a.repᘁ : C) _ _
      (exactPairingCongrRight (ψ a))
  obtain ⟨c, hc, d, hN⟩ := @exists_isNormalizedFrame_rescale k _ _ C _ _ _ _ _ _ (SimpleClass C)
    (fun a => a.rep) (fun a => (a.repᘁ : C)) (fun _ => inferInstance)
    (fun a => exactPairingCongrRight (ψ a)) hX hY h1 hr hl
  exact ⟨_, d, hN⟩

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] in
include k in
/-- In a fusion category every object decomposes into representatives of the classes of simple
objects, grouped by the class. -/
theorem nonempty_decomp_out [Fintype (SimpleClass C)] (V : C) :
    Nonempty (SquaredNorm.Decomp (fun a : SimpleClass C => a.rep) V) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  exact (nonempty_decomposition_out k V).elim fun D =>
    SquaredNorm.Decomp.nonempty_of_decomposition D

end Fusion

end SphericalCover

end CatLib.TensorCategory
