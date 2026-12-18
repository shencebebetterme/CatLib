/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:27:08 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Classification
public import CatLib.LinearAlgebra.RootedGraph.Abelian
public import CatLib.FusionCategory.Sphericalization.CyclotomicTransfer
public import CatLib.FusionCategory.Grading.GeneratorIndex

/-! # Cyclotomic obstructions to graph indices in fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCategory
open scoped Classical
open CategoryTheory Filter Polynomial
set_option backward.isDefEq.respectTransparency false

/-- The categorical obstruction in Calegari–Morrison–Snyder, Theorem 1.0.3.
In the finite-depth application the index is the dimension of the canonical
object of the even part. This formulation needs only that numerical realization. -/
theorem graph_exclusion (G : RootedGraph) : ∀ᶠ n in atTop, (G.tail n).IsAD ∨
    ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (C : Type*) [Category.{0} C] [FusionCategory k C] (X : C),
      (fusionFPDim k X : ℂ) ≠ (G.tail n).index := by
  filter_upwards [G.dichotomy] with n hn
  refine hn.imp_right fun h k _ _ _ C _ _ X e => h.2 ?_
  obtain ⟨m,z,pos,prim,mem⟩ := fusionFPDim_cyclotomic k C
  rw [← e]
  exact ⟨m,z,pos,prim,mem X⟩

/-- The positive FP character attains its house on every actual object. -/
theorem fp_house (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] (X : C) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    ‖σ (fusionFPDim k X : ℂ)‖ ≤ fusionFPDim k X := by
  let := SimpleClass.fintype k C
  let B := fusionBasedRingData (C := C) k
  have u := (fusionBasedRingData_isFusion (C := C) k).2
  rw [fusionFPDim_eq_basedRing]
  apply B.fpDim_conjugate_bound u (B.isTransitive_of_unital u) _ (fusionObjectClass_nonneg k X)
  let f := σ.toAlgHom.comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
  change aeval (f (B.fpDim (fusionObjectClass k X))) _ = 0
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category.{0} C] [FusionCategory k C]

theorem fp_cyclotomic (X : C) : IsCyclotomicInteger (fusionFPDim k X : ℂ) := by
  obtain ⟨m,z,pos,prim,mem⟩ := fusionFPDim_cyclotomic k C
  exact ⟨m,z,pos,prim,mem X⟩

omit [CharZero k] in
theorem norm_fp (X : C) : ‖(fusionFPDim k X : ℂ)‖ = fusionFPDim k X := by
  have nn := (norm_nonneg _).trans (fp_house k X (AlgEquiv.refl))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]

/-- Calegari–Morrison–Snyder, Lemma 3.0.4, for arbitrary objects.
At dimension two the limiting value is attained. -/
theorem fp_cos (X : C) (h : fusionFPDim k X ≤ 2) :
    fusionFPDim k X = 2 ∨ ∃ n : ℕ, 2 ≤ n ∧
      fusionFPDim k X = 2 * Real.cos (Real.pi/n) :=
  h.eq_or_lt.imp_right (CyclotomicMean.house_cos (fp_cyclotomic k X) (norm_fp k X) (fp_house k X))

/-- Calegari–Morrison–Snyder, Theorem 1.0.1, through degree three
of the squared dimension. -/
theorem fp_exceptional (X : C) (lo : 2 < fusionFPDim k X) (hi : fusionFPDim k X ≤ 76/33)
    (deg : (minpoly ℤ ((fusionFPDim k X : ℂ)^2)).natDegree ≤ 3) :
    CyclotomicMean.Exceptional (fusionFPDim k X) :=
  CyclotomicMean.degree_three (fp_cyclotomic k X) (fp_house k X) lo hi deg

/-- One finite set covers all fields, categories and objects in the interval. -/
theorem finite_dimensions : ∃ S : Finset ℝ, ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (D : Type*) [Category.{0} D] [FusionCategory K D] (X : D),
    2 < fusionFPDim K X → fusionFPDim K X ≤ 76/33 → fusionFPDim K X ∈ S := by
  refine ⟨(CyclotomicMean.finite_small.image Complex.re).toFinset,?_⟩
  intro K _ _ _ D _ _ X lo hi
  rw [Set.Finite.mem_toFinset]
  refine ⟨(fusionFPDim K X : ℂ),⟨fp_cyclotomic K X,⟨Complex.conj_ofReal _,?_,?_⟩⟩,rfl⟩
  · rwa [norm_fp]
  · exact fun σ => (fp_house K X σ).trans hi

theorem fp_reduction (X : C) (lo : 2 < fusionFPDim k X) (hi : fusionFPDim k X ≤ 76/33) :
    CyclotomicMean.Exceptional (fusionFPDim k X) ∨ (fusionFPDim k X : ℂ) ∈ CyclotomicMean.R 60060 :=
  CyclotomicMean.reduction (fp_cyclotomic k X) (fp_house k X) lo hi

theorem fp_reduce_thirteen (X : C) (lo : 2 < fusionFPDim k X) (hi : fusionFPDim k X ≤ 76/33) :
    CyclotomicMean.Exceptional (fusionFPDim k X) ∨ (fusionFPDim k X : ℂ) ∈ CyclotomicMean.R 4620 :=
  CyclotomicMean.reduce_thirteen (fp_cyclotomic k X) (fp_house k X) lo hi

theorem fp_reduce_420 (X : C) (lo : 2 < fusionFPDim k X) (hi : fusionFPDim k X ≤ 76/33) :
    CyclotomicMean.Exceptional (fusionFPDim k X) ∨ (fusionFPDim k X : ℂ) ∈ CyclotomicMean.R 420 :=
  CyclotomicMean.reduce_420 (fp_cyclotomic k X) (fp_house k X) lo hi

/-- The five values of Calegari–Morrison–Snyder, Theorem 1.0.1. -/
theorem fp_classification (X : C) (lo : 2 < fusionFPDim k X) (hi : fusionFPDim k X ≤ 76/33) :
    fusionFPDim k X = (Real.sqrt 7 + Real.sqrt 3)/2 ∨
    fusionFPDim k X = Real.sqrt 5 ∨
    fusionFPDim k X = 1 + 2*Real.cos (2*Real.pi/7) ∨
    fusionFPDim k X = (1 + Real.sqrt 5)/Real.sqrt 2 ∨
    fusionFPDim k X = (1 + Real.sqrt 13)/2 := by
  have eq : Real.sqrt (3 + Real.sqrt 5) = (1 + Real.sqrt 5)/Real.sqrt 2 := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
    linarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  have h := CyclotomicMean.classification (fp_cyclotomic k X) (fp_house k X) lo hi
  unfold CyclotomicMean.Exceptional CyclotomicMean.RadicalValue at h
  rw [eq] at h
  tauto

end CatLib.FusionCategory
