/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:11:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentRestriction
public import CatLib.FusionCategory.Grading.InducedWeights
public import CatLib.FusionCategory.Grading.NeutralDimension
public import CatLib.GroupTheory.QuotientTower
import CatLib.FusionCategory.Dimension.Dominant

/-!
# The index of the tensor functor on neutral components

The degree-one weight of the unit measures the Frobenius–Perron index
of the actual restriction to the two neutral fusion categories. The ambient
index is this index times the number of degrees lying over the tensor unit.
The result also applies when the original grading group is infinite.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k D G) (F : D ⥤ C) [F.Additive] [F.Monoidal]
    [(γ.degreeKernel (TensorConstituents.ofFunctor k F).toTensorRelation).Normal]
    (dom : IsDominant F)

local notation "R" => TensorConstituents.toTensorRelation (TensorConstituents.ofFunctor k F)
local notation "s" => TensorConstituents.surjective_of_dominant k F dom
local notation "d" => inducedGrading γ (R) (s)
local notation "K" => degreeKernel γ (R)
local notation "π" => QuotientGroup.mk' (K)

/-- One target support degree lifts to an entire coset of source degrees. -/
theorem support_induced_comap : γ.support = (d).support.comap (π) := by
  ext g
  rw [γ.mem_support_iff,Subgroup.mem_comap,(d).mem_support_iff]
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨j,r⟩ := TensorConstituents.exists_target k F i
    exact ⟨j,γ.induced_degree (R) (s) r⟩
  · rintro ⟨j,hj⟩
    obtain ⟨i,_,hg⟩ := (γ.induced_degree_iff (R) (s) j g).mp hj
    exact ⟨i,hg⟩

theorem card_support_induced :
    Nat.card γ.support = Nat.card (K) * Nat.card (d).support := by
  rw [γ.support_induced_comap F dom,Subgroup.card_comap_of_surjective
    _ (QuotientGroup.mk'_surjective _),QuotientGroup.ker_mk']

/-- The index of the restriction to degree one is the degree-one
regular weight of the unit. This needs no choice of right adjoint. -/
theorem inducedNeutral_index :
    fusionGlobalFPDim (C := γ.Component 1) k / fusionGlobalFPDim (C := (d).Component 1) k =
      γ.homWeight F 1 (𝟙_ C) := by
  let := γ.degreeKernel_finite (R)
  have e := γ.index_eq_card_mul F dom
  have nk : (Nat.card (K) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have ns : (Nat.card (d).support : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [γ.globalFPDim_eq_card_support_mul, (d).globalFPDim_eq_card_support_mul,
    γ.card_support_induced F dom,Nat.cast_mul,mul_assoc,mul_div_assoc,
    mul_div_mul_left _ _ ns] at e
  exact mul_left_cancel₀ nk e

/-- The degree-one restriction is an equivalence precisely when the
unit lifts contribute weight one in the source neutral category. -/
theorem inducedNeutral_isEquivalence_iff [F.Linear k] :
    (γ.inducedNeutral F dom).IsEquivalence ↔ γ.homWeight F 1 (𝟙_ C) = 1 := by
  rw [isEquivalence_iff_globalFPDim_of_dominant k _ (γ.inducedNeutral_dominant F dom),
    ← γ.inducedNeutral_index F dom]
  exact (div_eq_one_iff_eq (zero_lt_one.trans_le
    (one_le_fusionGlobalFPDim k ((d).Component 1))).ne').symm

/-- Equality in the numerical index bound detects an actual equivalence
of neutral fusion categories. -/
theorem inducedNeutral_isEquivalence_iff_index [F.Linear k] :
    (γ.inducedNeutral F dom).IsEquivalence ↔
      fusionGlobalFPDim (C := D) k / fusionGlobalFPDim (C := C) k = Nat.card (K) := by
  let := γ.degreeKernel_finite (R)
  rw [γ.inducedNeutral_isEquivalence_iff, γ.index_eq_card_mul F dom]
  exact ⟨fun h => by rw [h,mul_one],fun h =>
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') (h.trans (mul_one _).symm)⟩

end CatLib.FusionGrading
