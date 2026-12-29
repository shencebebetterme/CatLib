/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:35:41 +08:00
-/
module

public import CatLib.Classification.RankFour.RepA4.Central
public import CatLib.Modular.TwistTransport
public import CatLib.TensorCategory.Ribbon.UniquePivot
import CatLib.FusionCategory.FusionChannels.TensorRecognition
import CatLib.FusionCategory.NearIntegral.Balancing
import CatLib.FusionCategory.Witt.Positive

/-! # The intrinsic ribbon parameter for the A₄ fusion rule

All simple objects occur in the square of the dimension-three object.
This forces a unique pivotal structure and hence a unique ribbon structure
for each braiding. The twist of the exceptional simple detects symmetry.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.RepA4
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "T" => RankFour.Model.repA4.table

open FusionCenter
variable {C D : Type*} [Category* C] [Category* D] [FusionCategory ℂ C] [FusionCategory ℂ D]
    {e : Fin 4 ≃ SimpleClass C} {f : Fin 4 ≃ SimpleClass D}
    (h : categoryTable ℂ e = T) (k : categoryTable ℂ f = T)

include h

theorem full_square (i : SimpleClass C) : ∃ u : i.rep ⟶ (e 1).rep ⊗ (e 1).rep, u ≠ 0 := by
  obtain ⟨j,rfl⟩ := e.surjective i
  apply (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mp
  change 0 < categoryTable ℂ e 1 1 j
  rw [h]
  exact (show ∀ a : Fin 4, 0 < T 1 1 a by decide +kernel) j

theorem unique_pivot : Subsingleton (PivotalStructure C) :=
  subsingleton_pivotal_of_full_square ℂ _ (full_square h)

theorem pseudo_unitary : IsPseudoUnitary C := by
  let := SimpleClass.fintype ℂ C
  exact IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    (IsIntegralFusion.isWeaklyIntegral ℂ (integral h))

variable [BraidedCategory C] [BraidedCategory D]

theorem unique_ribbon : Subsingleton (RibbonStructure C) := by
  let := unique_pivot h
  exact RibbonStructure.subsingleton_of_unique_pivot C

theorem ribbon : Nonempty (RibbonStructure C) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  exact (pseudoUnitary_iff_positiveRibbon.mp (pseudo_unitary h)).nonempty

theorem positive (r : RibbonStructure C) :
    letI := BraidedFusionCategory.ofExisting ℂ C
    PositiveRibbon r := by
  let := BraidedFusionCategory.ofExisting ℂ C
  obtain ⟨s,p⟩ := pseudoUnitary_iff_positiveRibbon.mp (pseudo_unitary h)
  rw [(unique_ribbon h).elim r s]
  exact p

theorem symmetric_iff (r : RibbonStructure C) :
    (∀ X Y : C, Centralizes X Y) ↔ twistScalar ℂ r (e 1) = 1 := by
  let := SimpleClass.fintype ℂ C
  let := BraidedFusionCategory.ofExisting ℂ C
  constructor
  · intro c
    let i := e 1
    obtain ⟨u,hu⟩ := full_square h i
    have t := (twistScalar_smul_id ℂ r i).symm
    have n : u ≫ r.θ.hom.app (i.rep ⊗ i.rep) = r.θ.hom.app i.rep ≫ u := r.θ.hom.naturality u
    erw [scalarTwist_tensor r (c i.rep i.rep) t t,t,Linear.comp_smul,Linear.smul_comp,
      Category.comp_id,Category.id_comp] at n
    exact mul_left_cancel₀ (Vafa.twistUnit ℂ r i).ne_zero
      ((smul_left_injective ℂ hu n).trans (mul_one _).symm)
  · intro t
    apply (near h).exceptional_transparent_iff.mp
    exact (near h).central_of_twist_square r (fun i hi =>
      transparent h ((invertible_iff h i).mpr hi)) (by rw [t,one_pow]) (.inr t)

include k

theorem exceptional_map (E : LinearBraidedEquivalence ℂ C D) :
    SimpleClass.mapEquivalence E.equiv.functor (e 1) = f 1 := by
  let i := SimpleClass.mapEquivalence E.equiv.functor (e 1)
  have d : fusionFPDim ℂ i.rep = 3 := by
    rw [fusionFPDim_iso ℂ (SimpleClass.mapRepIso E.equiv.functor (e 1)),
      fusionFPDim_map ℂ E.equiv.functor (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
        (Functor.Monoidal.εIso _).symm,fpDim h]
    norm_num [dimensions]
  change i = f 1
  by_contra ne
  rw [fusionFPDim_rep_of_invertible ℂ i ((invertible_iff k i).mpr ne)] at d
  norm_num at d

theorem twist_map (r : RibbonStructure C) (s : RibbonStructure D)
    (E : LinearBraidedEquivalence ℂ C D) :
    twistScalar ℂ r (e 1) = twistScalar ℂ s (f 1) := by
  let := unique_pivot h
  rw [← exceptional_map h k E]
  exact (twistScalar_map_equivalence r s E.equiv
    (r.map_of_unique_pivot s E.equiv.functor) (e 1)).symm

end CatLib.RankFour.RepA4
