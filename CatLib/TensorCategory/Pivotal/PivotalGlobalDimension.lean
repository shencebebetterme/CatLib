/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.PivotalTensor
public import CatLib.TensorCategory.Pivotal.SimpleTrace
public import CatLib.FusionCategory.Center.CentralEnd

/-! # Positivity of the global pivotal dimension over the complex numbers

Frobenius reciprocity makes multiplication by a dual the transpose of the
original fusion matrix. Applying both matrices to the dimension character
shows that dual simple objects have complex conjugate pivotal dimensions.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib
open scoped ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
/-- The unit is simple and is its own tensor square, so its nonzero pivotal
dimension is one. -/
theorem pivotalDimension_unit_over (p : PivotalStructure C) : pivotalDimension k p (𝟙_ C) = 1 := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let d := pivotalDimension k p (𝟙_ C)
  have hn : d ≠ 0 := fun h => simple_leftQuantumTrace_ne_zero k (𝟙_ C) (p.iso.app (𝟙_ C))
    ((map_eq_zero_iff (TensorCategory.unitEndEquiv (C := C) (k := k)).symm
      (TensorCategory.unitEndEquiv (C := C) (k := k)).symm.injective).mp h)
  have h : d * d = d := (pivotalDimension_tensor k p (𝟙_ C) (𝟙_ C)).symm.trans
    (congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (pivotalDimension_iso p (λ_ (𝟙_ C))))
  exact (mul_eq_left₀ hn).mp (by simpa [mul_comm] using h)

end

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
/-- The unit is simple and is its own tensor square, so its nonzero pivotal
dimension is one. -/
theorem pivotalDimension_unit (p : PivotalStructure C) : pivotalDimension ℂ p (𝟙_ C) = 1 :=
  pivotalDimension_unit_over ℂ p

private theorem dimension_norm_sum_pos (p : PivotalStructure C) :
    0 < ∑ i : SimpleClass C, Complex.normSq (pivotalDimension ℂ p i.rep) := by
  apply Finset.sum_pos' (fun i _ => Complex.normSq_nonneg _)
  refine ⟨fusionUnitClass ℂ, Finset.mem_univ _, ?_⟩
  have h : pivotalDimension ℂ p (fusionUnitClass (C := C) ℂ).rep = 1 :=
    (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  simp [h]

/-- Duality acts as complex conjugation on the pivotal dimension character. -/
theorem pivotalDimension_dual_conj (p : PivotalStructure C)
    (i : SimpleClass C) :
    pivotalDimension ℂ p (fusionDualClass ℂ i).rep = conj (pivotalDimension ℂ p i.rep) := by
  let d (j : SimpleClass C) := pivotalDimension ℂ p j.rep
  let N (a b c : SimpleClass C) := fusionMultiplicity ℂ a.rep b.rep c.rep
  have ch (a b : SimpleClass C) : d a * d b = ∑ c, (N a b c : ℂ) * d c :=
    (pivotalDimension_tensor ℂ p a.rep b.rep).symm.trans (pivotalDimension_sum_simples ℂ p _)
  have tr (j t : SimpleClass C) : N (fusionDualClass ℂ i) j t = N i t j := by
    have h := congrArg (fun M : Matrix (SimpleClass C) (SimpleClass C) ℤ => M t j) (simpleFusionMatrix_dual ℂ i)
    exact Int.natCast_inj.mp h
  let s := ∑ j, d j * conj (d j)
  have hsz : s ≠ 0 := by
    change ∑ j, d j * conj (d j) ≠ 0
    simp_rw [Complex.mul_conj]
    exact_mod_cast (dimension_norm_sum_pos p).ne'
  apply mul_right_cancel₀ hsz
  change d (fusionDualClass ℂ i) * s = conj (d i) * s
  calc
    _ = ∑ j, (d (fusionDualClass ℂ i) * d j) * conj (d j) := by simp [s, Finset.mul_sum, mul_assoc]
    _ = ∑ j, ∑ t, (N i t j : ℂ) * d t * conj (d j) := by simp_rw [ch, Finset.sum_mul, tr]
    _ = ∑ t, d t * conj (d i * d t) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      rw [ch, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm, mul_assoc]
    _ = _ := by simp [s, Finset.mul_sum, mul_left_comm]

/-- The dimension of the induced unit is a strictly positive real number. -/
theorem inductionEnd_unit_dimension_pos (p : PivotalStructure C) :
    0 < (pivotalDimension ℂ p (inductionEnd (𝟙_ C))).re := by
  have dim (i : SimpleClass C) : pivotalDimension ℂ p (i.repᘁ : C) = conj (pivotalDimension ℂ p i.rep) := by
    let := simple_rightDual ℂ i.rep
    let e := SimpleClass.repOfIso (i.repᘁ : C)
    exact (congrArg _ (pivotalDimension_iso p e.symm)).trans (pivotalDimension_dual_conj p i)
  unfold inductionEnd
  rw [pivotalDimension_biproduct]
  simp_rw [pivotalDimension_tensor, pivotalDimension_unit, mul_one, dim, Complex.mul_conj]
  simpa using dimension_norm_sum_pos p

end CatLib.FusionCenter
