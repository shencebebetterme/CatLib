/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:05:59 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransverseCover
public import CatLib.FusionCategory.Center.NondegeneratePairs
public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.FusionRing.Grading.MatchedProducts

/-! # The inverse diagonal and the multiplication functor of a nondegenerate category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "ZC" => Center C
local notation "Alg" => centralInductionObj k (𝟙_ C)
attribute [local instance] FusionCategory.center
variable [Fintype (SimpleClass (Center C))]
local notation "Sub" => ClosedSimpleClasses k (Center C)
open Nondegenerate
local notation "FR" => fusionBasedRingData (C := C) k
local notation "I" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) k
variable (nd : IsMugerNondegenerate C)

/-- The two braided embeddings give a product labelling of the center. -/
def centerPairs (nd : IsMugerNondegenerate C) : PairLabels k C C (Center C) where
  equiv := braidedPairEquiv k nd
  unit := by
    let F := Center.ofBraided C
    let H := reverseBraided (A := C)
    let a : F.obj (u).rep ≅ 𝟙_ ZC := F.mapIso (fusionUnitClassRepIso k) ≪≫
      (Functor.Monoidal.εIso F).symm
    let b : H.obj (u).rep ≅ 𝟙_ ZC := H.mapIso (fusionUnitClassRepIso k) ≪≫
      (Functor.Monoidal.εIso H).symm
    let e := braidedPairLabelRepIso (K := k) nd u u ≪≫ (a ⊗ᵢ b) ≪≫
      (λ_ (𝟙_ ZC)) ≪≫ (fusionUnitClassRepIso k).symm
    simpa only [SimpleClass.of_rep,braidedPairEquiv_apply] using SimpleClass.of_eq_iff.mpr ⟨e⟩
  fusion := braidedPairLabel_fusion k nd

local notation "L" => centerPairs k nd
local notation "p" => PairLabels.equiv (centerPairs k nd)

def centerPairForget (i j : I) :
    (p (i,j)).rep.1 ≅ i.rep ⊗ j.rep :=
  (Center.forget C).mapIso (braidedPairLabelRepIso (K := k) nd i j)

theorem pair_to_unit (i j : I) :
    Module.finrank k ((p (i,j)).rep.1 ⟶ 𝟙_ C) ≠ 0 ↔ j = fusionDualClass k i := by
  let e := Linear.homCongr k (centerPairForget k nd i j) (fusionUnitClassRepIso k).symm
  rw [e.finrank_eq,← simple_hom_finrank_swap k (u).rep]
  change fusionMultiplicity k i.rep j.rep (u).rep ≠ 0 ↔ _
  rw [← Nat.cast_ne_zero (R := ℤ),fusionMultiplicity_unit]
  have iff : i = fusionDualClass k j ↔ j = fusionDualClass k i := by
    constructor <;> intro h <;> rw [h,fusionDualClass_involutive k]
  simp [iff]

theorem transversal_pairs (P : PairSupport (FR) (FR)) :
    Transversal k ((L).subcategory P).property (Alg) ↔ ∀ i, P.rel i ((FR).dual i) → i = u := by
  rw [transversal_iff_simple]
  constructor
  · intro h i hi
    by_contra ne
    have n : p (i,fusionDualClass k i) ≠ fusionUnitClass k := by
      rw [← (L).unit]
      exact fun e => ne (congrArg Prod.fst ((L).equiv.injective e))
    exact (pair_to_unit k nd i _).mpr rfl
      (h _ (((L).mem_subcategory P i _).mpr hi) n)
  intro h b hb ne
  obtain ⟨⟨i,j⟩,rfl⟩ := (L).equiv.surjective b
  by_contra nz
  obtain rfl := (pair_to_unit k nd i j).mp nz
  have e := h i (((L).mem_subcategory P i _).mp hb)
  have dual : fusionDualClass k u = u := by
    apply (FR).basis.injective
    change (FR).basis ((FR).dual u) = (FR).basis u
    rw [← (FR).anti_basis,show (FR).basis u = 1 from fusionClassBasis_unit k,
      map_one,MulOpposite.unop_one]
  exact ne (by rw [e,dual,(L).unit])

theorem dimension_pairs (P : PairSupport (FR) (FR))
    (tr : Transversal k ((L).subcategory P).property (Alg)) :
    ((L).subcategory P).fpDim = fusionGlobalFPDim (C := C) k ↔
      ∀ x, ∃ i j, P.rel i j ∧ (FR).Occurs i j x := by
  rw [transverse_dimension_iff k _ tr]
  have occ (x i j : I) :
      (∃ f : x.rep ⟶ (p (i,j)).rep.1, f ≠ 0) ↔ (FR).Occurs i j x := by
    rw [fusion_occurs_iff,← Nat.pos_iff_ne_zero,← Module.finrank_pos_iff_exists_ne_zero (R := k),
      (Linear.homCongr k (Iso.refl x.rep) (centerPairForget k nd i j)).finrank_eq]
    rfl
  constructor
  · intro h x
    obtain ⟨b,hb,v⟩ := h x
    obtain ⟨⟨i,j⟩,rfl⟩ := (L).equiv.surjective b
    exact ⟨i,j,((L).mem_subcategory P i j).mp hb,(occ x i j).mp v⟩
  intro h x
  obtain ⟨i,j,r,v⟩ := h x
  exact ⟨_,((L).mem_subcategory P i j).mpr r,(occ x i j).mpr v⟩

end CatLib.FusionCenter
