/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:32:09 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.CodegreeField
public import CatLib.FusionCategory.Codegree.CharacterRank
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.NumberTheory.CyclicCubicEmbeddings
public import CatLib.FusionCategory.Frobenius.FPCodegree
public import CatLib.FusionCategory.Sphericalization.PerronConjugate

/-! # Three conjugate rows of the Perron character

The simple dimensions generate the totally real field in the pseudo-unitary case.
The Gram matrix of their three embeddings has the conjugates of the global
dimension on the diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CategoryTheory MonoidalCategory IntrinsicSphericalization CharacterProjector CyclicCubic
open InducedUnit Frobenius.Tower.OrbitDegree
open scoped Classical ComplexConjugate
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "K" => dimensionField C

theorem frame (deg : Module.finrank ℚ K = 3) : Nonempty (Frame K) :=
  Frame.exists_frame deg fun z hz =>
    Complex.conj_eq_iff_re.mp (dimensionField_conjugates_real C ⟨z,hz⟩ 1)

theorem simple_mem (pu : IsPseudoUnitary C) (i : I) : (fusionFPDim ℂ i.rep : ℂ) ∈ K := by
  rw [← simpleDimension_eq_fpDim_of_pseudoUnitary pu]
  exact IntermediateField.subset_adjoin ℚ (Set.range (simpleDimension C)) ⟨i,rfl⟩

theorem simple_int (i : I) : IsIntegral ℤ (fusionFPDim ℂ i.rep : ℂ) := by
  simpa using grothendieck_character_isIntegral d (GrothendieckRing.of i.rep)

variable (F : Frame (dimensionField C))

/-- The three Perron characters in cyclic order. -/
def perron (i : Fin 3) : R := (F.σ ^ i.val).toRingHom.comp d

/-- A column restricted to the three conjugate Perron rows. -/
def column (i : I) : Triple := F.vector (fusionFPDim ℂ i.rep : ℂ)

theorem perron_simple (j : Fin 3) (i : I) :
    perron F j (GrothendieckRing.of i.rep) = (F.σ ^ j.val) (fusionFPDim ℂ i.rep : ℂ) := by
  simp [perron]

theorem perron_codegree (j : Fin 3) : dualCodegree (perron F j) = (F.σ ^ j.val) D := by
  rw [perron,dualCodegree_comp,fp_codegree]
  rfl

theorem perron_injective (pu : IsPseudoUnitary C) : Function.Injective (perron F) := by
  intro i j h
  apply F.e.injective
  have eq : (dimensionField C).val.comp (F.e i).toAlgHom = (dimensionField C).val.comp (F.e j).toAlgHom := by
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨a,rfl⟩
    change (F.e i _ : ℂ) = (F.e j _ : ℂ)
    rw [← F.lift,← F.lift]
    change (F.σ ^ i.val) (simpleDimension C a) = (F.σ ^ j.val) (simpleDimension C a)
    rw [simpleDimension_eq_fpDim_of_pseudoUnitary pu,← perron_simple,← perron_simple,h]
  ext z
  exact DFunLike.congr_fun eq z

theorem perron_closed (pu : IsPseudoUnitary C) (τ : G) (j : Fin 3) :
    ∃ i, τ.toRingHom.comp (perron F j) = perron F i := by
  obtain ⟨i,hi⟩ := F.orbit (τ * F.σ^j.val)
  refine ⟨i,GrothendieckRing.ringHom_ext fun X => ?_⟩
  have on (a : I) : τ.toRingHom.comp (perron F j) (GrothendieckRing.of a.rep) =
      perron F i (GrothendieckRing.of a.rep) := by
    rw [RingHom.comp_apply,perron_simple,perron_simple]
    exact hi _ (simple_mem pu a)
  rw [GrothendieckRing.of_eq_sum_simples ℂ X,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [map_zsmul,map_zsmul,on]

theorem column_eq (pu : IsPseudoUnitary C) (i : I) (j : Fin 3) :
    (column F i j : ℂ) = perron F j (GrothendieckRing.of i.rep) := by
  rw [perron_simple]
  exact F.ofReal (simple_mem pu i) j

theorem column_mem (pu : IsPseudoUnitary C) (i : I) : column F i ∈ F.order.toSubring :=
  F.mem_order (simple_mem pu i) (simple_int i)

@[simp] theorem column_unit : column F (fusionUnitClass ℂ) = 1 := by
  ext i
  simp only [column,Frame.vector,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,
    Complex.ofReal_one,map_one,Complex.one_re,Pi.one_apply]

@[simp] theorem column_zero (i : I) : column F i 0 = fusionFPDim ℂ i.rep := by
  simp [column]

theorem gram (pu : IsPseudoUnitary C) (i j : Fin 3) :
    ∑ u : I, column F u i * column F u j = if i = j then F.vector D i else 0 := by
  have h := Codegree.cross_character (perron F i) (perron F j)
  rw [(perron_injective F pu).eq_iff,perron_codegree] at h
  apply Complex.ofReal_injective
  by_cases eq : i = j <;> simpa only [eq,ite_true,ite_false,Complex.ofReal_sum,Complex.ofReal_mul,← column_eq F pu,Complex.conj_ofReal,
    apply_ite Complex.ofReal,Complex.ofReal_zero,F.ofReal globalFPDim_mem_dimensionField] using h

theorem global_bounds (pu : IsPseudoUnitary C) (i : Fin 3) :
    0 < F.vector D i ∧ F.vector D i ≤ fusionGlobalFPDim (C := C) ℂ := by
  refine ⟨?_,?_⟩
  · simpa only [perron_codegree] using! dualCodegree_positive (perron F i)
  · have eq : ∑ u : I, column F u i ^ 2 = F.vector D i := by simpa [sq] using! gram F pu i i
    rw [← eq,fusionGlobalFPDim_eq_sum]
    apply Finset.sum_le_sum
    intro u _
    have bound := (conjugate_simpleDimension_perron (F.σ ^ i.val) u).2
    rw [simpleDimension_eq_fpDim_of_pseudoUnitary pu,← F.ofReal (simple_mem pu u),
      Complex.norm_real,Real.norm_eq_abs] at bound
    simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) bound 2

end CatLib.RankFive.Cubic
