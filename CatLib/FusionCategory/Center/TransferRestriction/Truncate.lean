/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:04:22 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionBlock
public import CatLib.FusionCategory.Center.SubcategoryProjector
public import CatLib.FusionCategory.Center.FormalCodegreeFusion

/-! # Restriction of the transfer algebra to a fusion subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit.TransferRestriction
open CategoryTheory MonoidalCategory Limits Finset
open FusionCenter CharacterProjector
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000
set_option quotPrecheck false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (S : ClosedSimpleClasses ℂ C) (p : PivotalStructure C)
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)
local notation "W" => fun i : SimpleClass C => (SimpleClass.rep i ⊗ 𝟙_ C) ⊗ ((SimpleClass.rep i)ᘁ : C)
local notation "T" => transferBasis p
local notation "Q" => univ.filter S.mem
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)
local notation "tr" => underlyingPivotalTrace ℂ p U

def restrict : (U ⟶ U) →ₗ[ℂ] (U ⟶ U) where
  toFun a := ∑ i ∈ Q, (T).repr a i • T i
  map_add' a b := by simp only [map_add,Finsupp.add_apply,add_smul,sum_add_distrib]
  map_smul' c a := by simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_smul,smul_sum]

theorem basis (i : I) : restrict S p (T i) = if S.mem i then T i else 0 := by
  change ∑ j ∈ Q, (T).repr (T i) j • T j = _
  rw [Module.Basis.repr_self]
  have off (j : I) (ne : j ≠ i) : (Finsupp.single i (1:ℂ)) j • T j = 0 := by
    rw [Finsupp.single_eq_of_ne ne]
    exact zero_smul ℂ (T j)
  by_cases hi : S.mem i
  · rw [sum_eq_single_of_mem i (mem_filter.mpr ⟨mem_univ _,hi⟩) (fun j _ => off j),
      Finsupp.single_eq_same,ite_eq_left hi]
    exact one_smul ℂ (T i)
  · rw [ite_eq_right hi]
    exact sum_eq_zero (fun j hj => off j (fun e => hi (e ▸ (mem_filter.mp hj).2)))

theorem right_mem (i j l : I) (hi : S.mem i)
    (nz : fusionMultiplicity ℂ i.rep j.rep l.rep ≠ 0) :
    S.mem j ↔ S.mem l := by
  refine ⟨fun hj => S.mul i j l hi hj nz,fun hl => ?_⟩
  have e : fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ (i.repᘁ : C) l.rep j.rep :=
    (congrArg (fun M => (M : Matrix I I ℕ) j l) (fusionMatrix_rightDual ℂ i.rep)).symm
  rw [e] at nz
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
  let := mono_of_nonzero_from_simple hf
  exact (S.simple_rep _).mp (S.isTensor.of_mono f
    (S.isTensor.tensor (S.rightDual_mem ((S.simple_rep _).mpr hi)) ((S.simple_rep _).mpr hl)))

theorem mul_basis (i j : I) (hi : S.mem i) :
    restrict S p (T j ≫ T i) = restrict S p (T j) ≫ T i := by
  have mul : T j ≫ T i = ∑ l : I, fusionMultiplicity ℂ i.rep j.rep l.rep • T l := by
    simpa only [transferBasis_apply] using transferEnd_fusion ℂ p i j
  rw [basis,ite_comp,zero_comp,mul,map_sum]
  rw [← show (∑ l : I, if S.mem j then fusionMultiplicity ℂ i.rep j.rep l.rep • T l else 0) =
      if S.mem j then ∑ l : I, fusionMultiplicity ℂ i.rep j.rep l.rep • T l else 0 from by
      split <;> simp [*]]
  apply sum_congr rfl
  intro l _
  rw [map_nsmul,basis]
  by_cases e : fusionMultiplicity ℂ i.rep j.rep l.rep = 0
  · simp [e]
  rw [right_mem S i j l hi e]
  split <;> simp

theorem mul (a b : U ⟶ U) :
    restrict S p (a ≫ restrict S p b) = restrict S p a ≫ restrict S p b := by
  suffices ∀ i : I, S.mem i → restrict S p (a ≫ T i) = restrict S p a ≫ T i by
    change restrict S p (a ≫ ∑ i ∈ Q, (T).repr b i • T i) =
      restrict S p a ≫ ∑ i ∈ Q, (T).repr b i • T i
    rw [Preadditive.comp_sum,map_sum,Preadditive.comp_sum]
    exact sum_congr rfl fun i hi => by rw [Linear.comp_smul,map_smul,this i (mem_filter.mp hi).2,
      Linear.comp_smul]
  intro i hi
  rw [← (T).sum_repr a,Preadditive.sum_comp,map_sum,map_sum,Preadditive.sum_comp]
  exact sum_congr rfl fun j _ => by rw [Linear.smul_comp,map_smul,mul_basis S p i j hi,map_smul,
    Linear.smul_comp]

theorem trace (a : U ⟶ U) : tr (restrict S p a) = tr a := by
  rw [← (T).sum_repr a,map_sum,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul,basis,map_smul,map_smul]
  split
  · rfl
  · rename_i hi
    rw [map_zero,transferBasis_apply,show tr (transferEnd ℂ p i.rep) = 0 from
      transferEnd_trace_nonunit ℂ p i (fun e => hi (e.symm ▸ S.unit))]

def Central : Prop := ∀ i : I, S.mem i → ∀ j l : I,
    fusionMultiplicity ℂ i.rep j.rep l.rep = fusionMultiplicity ℂ j.rep i.rep l.rep

variable {S} (hc : Central S)
include hc

theorem commute_basis (i : I) (hi : S.mem i) (a : U ⟶ U) : T i ≫ a = a ≫ T i := by
  rw [← (T).sum_repr a,Preadditive.comp_sum,Preadditive.sum_comp]
  apply sum_congr rfl
  intro j _
  rw [Linear.comp_smul,Linear.smul_comp,transferBasis_apply,transferBasis_apply,
    transferEnd_fusion,transferEnd_fusion]
  simp only [hc i hi]

theorem commute (a b : U ⟶ U) : restrict S p a ≫ b = b ≫ restrict S p a := by
  change (∑ i ∈ Q, (T).repr a i • T i) ≫ b = b ≫ ∑ i ∈ Q, (T).repr a i • T i
  rw [Preadditive.sum_comp,Preadditive.comp_sum]
  exact sum_congr rfl fun i hi => by rw [Linear.smul_comp,Linear.comp_smul,
    commute_basis p hc i (mem_filter.mp hi).2]

end CatLib.InducedUnit.TransferRestriction
