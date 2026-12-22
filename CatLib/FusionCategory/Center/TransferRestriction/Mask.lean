/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 07:06:17 +08:00
-/
module

public import CatLib.FusionCategory.Center.TransferRestriction.Truncate

/-! # The summands of the induced unit indexed by a central subring -/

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


def mask : U.1 ⟶ U.1 := ∑ i ∈ Q, biproduct.π (W) i ≫ biproduct.ι (W) i

theorem inc (i : I) : biproduct.ι (W) i ≫ mask S =
    if S.mem i then biproduct.ι (W) i else 0 := by
  rw [mask,Preadditive.comp_sum]
  simp [biproduct.ι_π_assoc,dite_comp]

theorem proj (i : I) : mask S ≫ biproduct.π (W) i =
    if S.mem i then biproduct.π (W) i else 0 := by
  rw [mask,Preadditive.sum_comp]
  simp [biproduct.ι_π,comp_dite]

@[reassoc] theorem idem : mask S ≫ mask S = mask S := by
  apply biproduct.hom_ext'
  intro i
  rw [← Category.assoc,inc]
  split
  · simp [inc, *]
  · simp

variable {S} (hc : Central S)
include hc
theorem block (k i j : I)
    (test : S.mem j ∧ ¬ (S.mem k ↔ S.mem i) ∨ S.mem k ∧ ¬ (S.mem j ↔ S.mem i)) :
    biproduct.ι (W) i ≫ (T k).f ≫ biproduct.π (W) j = 0 := by
  rw [transferBasis_apply]
  apply transfer_block_zero
  intro f
  by_contra nf
  have nz : fusionMultiplicity ℂ j.rep k.rep i.rep ≠ 0 :=
    Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨f,nf⟩)
  rcases test with ⟨hj,b⟩|⟨hk,b⟩
  · exact b (right_mem S j k i hj nz)
  · exact b (right_mem S k j i hk (by rw [hc k hk]; exact nz))

theorem restrict_basis (k : I) :
    mask S ≫ (T k).f ≫ mask S = (restrict S p (T k)).f ≫ mask S := by
  rw [basis]
  apply biproduct.hom_ext'
  intro i
  apply biproduct.hom_ext
  intro j
  rw [← Category.assoc,← Category.assoc,inc]
  simp only [Category.assoc,proj]
  by_cases hj : S.mem j
  · rw [ite_eq_left hj]
    by_cases hk : S.mem k
    · rw [ite_eq_left hk]
      by_cases hi : S.mem i
      · rw [ite_eq_left hi]
      rw [ite_eq_right hi,zero_comp,block p hc k i j (Or.inl ⟨hj,fun e => hi (e.mp hk)⟩)]
    · rw [ite_eq_right hk,show (0 : U ⟶ U).f = 0 from rfl,zero_comp,comp_zero]
      by_cases hi : S.mem i
      · rw [ite_eq_left hi,block p hc k i j (Or.inl ⟨hj,fun e => hk (e.mpr hi)⟩)]
      rw [ite_eq_right hi,zero_comp]
  simp [hj]

theorem compressed (a : U ⟶ U) :
    mask S ≫ a.f ≫ mask S = (restrict S p a).f ≫ mask S := by
  rw [← (T).sum_repr a]
  let F := Center.forget C
  let b := ∑ i : I, (T).repr a i • T i
  change mask S ≫ F.map b ≫ mask S = F.map (restrict S p b) ≫ mask S
  unfold b
  rw [F.map_sum,map_sum,F.map_sum,Preadditive.sum_comp,Preadditive.comp_sum,Preadditive.sum_comp]
  apply sum_congr rfl
  intro i _
  rw [F.map_smul,map_smul,F.map_smul,Linear.smul_comp,Linear.comp_smul,Linear.smul_comp]
  exact congrArg ((T).repr a i • ·) (restrict_basis p hc i)

end CatLib.InducedUnit.TransferRestriction
