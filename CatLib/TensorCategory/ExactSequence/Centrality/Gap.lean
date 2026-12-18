/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:26:23 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Equivariant
public import CatLib.TensorCategory.ExactSequence.IndexTwo
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.Center.FPDimension
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Small index from a gap in simple dimensions of the center -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace TensorFunctor
open RelativeCenter FiniteTensorCategory
universe v
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*}
    [Category.{v} C] [Category.{v} D] [FusionCategory k C] [FiniteTensorCategory k D]
    {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
    {R : D ⥤ C} (b : F ⊣ R)
local notation "U" => 𝟙_ (RelativeCenter F)
local notation "A" => rightObj b U
attribute [local instance] FusionCenter.centerRigid fusionCategory_center
local instance : FusionCategory k (Center C) := FusionCategory.center k C

theorem center_dimension (Z : Center C) :
    fusionFPDim k Z = fpDim k Z.1 := by
  rw [finiteTensorFPDim_eq_fusionFPDim]
  exact (fusionFPDim_map k (Center.forget C)
    (fun X Y => (μIso _ X Y).symm) (εIso _).symm Z).symm

theorem pushed_simple {Z : Center C} (j : Z ⟶ A) (nz : j ≠ 0)
    (dim : fusionFPDim k Z = 1) : IsSumOfTensorUnits ((push F).obj Z) := by
  let q := (rightEquiv b U Z).symm j
  have ne : q.f ≠ 0 := by
    intro h
    apply nz
    apply Center.ext
    change j.f = 0
    apply (b.homEquiv _ _).symm.injective
    change q.f = F.map 0 ≫ _
    rw [h,F.map_zero,zero_comp]
  let : Simple (𝟙_ D) := RingCategory.simpleUnit k
  change (q.f : F.obj Z.1 ⟶ 𝟙_ D) ≠ 0 at ne
  let : Epi q.f := epi_of_nonzero_to_simple (Y := 𝟙_ D) ne
  have : IsIso q.f := by
    apply isIso_of_epi_of_fpDim_eq k
    change fpDim k (F.obj Z.1) = fpDim k (𝟙_ D)
    rw [(IsTensorFunctor.toQuasiTensorStructure k F).finiteFPDim_map k,
      ← center_dimension k,dim,fpDim_unit]
  let : IsIso ((forget F).map q) := this
  let := isIso_of_reflects_iso q (forget F)
  exact IsSumOfTensorUnits.unit.iso (asIso q).symm

set_option maxHeartbeats 700000 in
theorem central_of_gap (d : DominantBySubobjects F) {p : ℝ} (large : 1 < p)
    (dim : globalFPDim k C / globalFPDim k D = p)
    (gap : ∀ Z : Center C, Simple Z → fusionFPDim k Z + 1 ≤ p → fusionFPDim k Z = 1) :
    IsNormalTensorFunctor F ∧ Central k b := by
  have da : fusionFPDim k (A) = p := (center_dimension k (A)).trans ((index k b d).trans dim)
  let u := rightEquiv b U _ (pushUnitIso F).inv
  have nu : u ≠ 0 := by
    intro h
    have e := (rightEquiv b U _).symm_apply_apply (pushUnitIso F).inv
    change (rightEquiv b U _).symm u = _ at e
    rw [h] at e
    have z := congrArg RelativeCenter.Hom.f e
    change F.map 0 ≫ b.counit.app _ = _ at z
    rw [F.map_zero,zero_comp] at z
    let : Simple (𝟙_ D) := RingCategory.simpleUnit k
    exact Simple.not_isZero (𝟙_ D) (IsZero.of_epi_eq_zero
      ((forget F).map (pushUnitIso F).inv) z.symm)
  have ns : ¬ Simple (A) := by
    intro h
    let : Simple (𝟙_ (Center C)) := FusionCategory.simpleUnit k
    let := isIso_of_hom_simple nu
    have w := fusionFPDim_iso k (asIso u)
    rw [fusionFPDim_unit,da] at w
    exact large.ne w
  obtain ⟨m,V,s,⟨i⟩⟩ := IsMultifusionCategory.semisimple (k := k) (A)
  have trivial : tensorKernel (push F) (A) := by
    refine IsSumOfTensorUnits.iso (X := ⨁ ((push F).obj ∘ V)) (IsSumOfTensorUnits.sum ?_)
      (((push F).mapIso i ≪≫ (push F).mapBiproduct V).symm)
    intro t
    let j := biproduct.ι V t ≫ i.inv
    let := s t
    have nj : j ≠ 0 := fun h => Simple.not_isZero _ (IsZero.of_mono_eq_zero _ h)
    have proper : ¬ IsIso j := fun h => ns (Simple.of_iso (asIso j).symm)
    apply pushed_simple k b j nj
    apply gap _ (s t)
    rw [← da]
    exact fusionFPDim_gap_of_mono k j proper
  let a := (leftFromRight b).2
  have n := (IsNormalTensorFunctor.iff_right k a b).mpr
    (IsSumOfTensorUnits.map (forget F) trivial)
  exact ⟨n,(central_iff k a b n).mpr ((normal_push_iff k a b).mpr trivial)⟩


omit [CharZero k] in
theorem Realized.card {G : Type} [Group G] [Fintype G] (h : Realized k b (G := G))
    (d : DominantBySubobjects F) :
    globalFPDim k C / globalFPDim k D = (Fintype.card G : ℝ) := by
  obtain ⟨t,c,i,_⟩ := h
  have eq := fpDim_iso k (@asIso _ _ _ _ _ i)
  rw [fpDim_biproduct] at eq
  rw [← index k b d,← (IsTensorFunctor.toQuasiTensorStructure k F).finiteFPDim_map k]
  simpa only [fpDim_unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using! eq

include b in
theorem cyclic_of_gap (d : DominantBySubobjects F) {p : ℕ} (prime : p.Prime)
    (dim : globalFPDim k C / globalFPDim k D = (p : ℝ))
    (gap : ∀ Z : Center C, Simple Z → fusionFPDim k Z + 1 ≤ (p : ℝ) → fusionFPDim k Z = 1) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nat.card G = p ∧ IsCyclic G ∧
      Equivariantization k F G := by
  obtain ⟨n,c⟩ := central_of_gap k b d (by exact_mod_cast prime.one_lt) dim gap
  obtain ⟨G,gr,fin,h⟩ := (recognition k b (leftFromRight b).2 n d).mp c
  have card : Nat.card G = p := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (h.card k b d).symm.trans dim
  let : Fact p.Prime := ⟨prime⟩
  exact ⟨G,gr,fin,card,isCyclic_of_prime_card card,equivariantization_of_realized k b d h⟩

/-- Theorem 6.1. The index-two result needs no integrality assumption. -/
theorem equivariantization_two (d : DominantBySubobjects F)
    (dim : globalFPDim k C / globalFPDim k D = 2) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), Nat.card G = 2 ∧ IsCyclic G ∧
      Equivariantization k F G := by
  let := colimits k (F := F)
  let := FiniteRightAdjoint.isLeftAdjoint k F
  apply cyclic_of_gap k (Adjunction.ofIsLeftAdjoint F) d Nat.prime_two (by simpa using dim)
  intro Z s h
  have l := one_le_fusionFPDim_of_nonzero k Z (Simple.not_isZero _)
  norm_num at h
  linarith

end TensorFunctor
end CatLib
