/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:19:44 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCFields
public import CatLib.TensorCategory.Exactness.TensorImages

/-! # The vector dimension and its square in the symplectic categories -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory FusionCenter DynkinType IntermediateField
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000
open Finset Real
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "κ" => shiftedLevel (T) k
local notation "J" => Bool × Fin n
local notation "V" => exterior hn hk 1
open MonoidalCategory

theorem vector_sum : ((V).qdim : ℂ) =
    ∑ i : Fin n, (v hn k ^ (i.val+1) + (v hn k ^ (i.val+1))⁻¹) := by
  let a := (V)
  let ha := vector_minuscule hn hk
  let : Fintype a.Orbit := a.orbitFintype
  let : Fintype (a.minusculeModule ha).Index := a.orbitFintype
  let f : (J) → a.Orbit := fun j => ⟨_,vector_mem hn hk j⟩
  have inj : Function.Injective f := fun i j h =>
    step_injective ((T).dynkinCoordinates.symm.injective (congrArg Subtype.val h))
  have onto : Function.Surjective f := by
    intro x
    obtain ⟨j,hj⟩ := vector_orbit hn hk x
    refine ⟨j,Subtype.ext ?_⟩
    change (T).dynkinCoordinates.symm (step j) = x.val
    rw [← hj,Equiv.symm_apply_apply]
  let e := Equiv.ofBijective f ⟨inj,onto⟩
  have h : (a.qdim : ℂ) = ∑ j : J, value hn k 0 (step j) := by
    rw [← (T).character_qdim k a,← (T).character_of_weights k (a.minusculeModule ha).p a
      (a.minuscule_hasWeylCharacter ha)]
    symm
    refine Fintype.sum_equiv e _ _ fun j => ?_
    change _ = (T).phase k (Weight.vacuum (T) k) ((T).dynkinCoordinates.symm
      ((T).dynkinCoordinates ((T).dynkinCoordinates.symm (step j))))
    rw [Equiv.symm_apply_apply]
    rfl
  change (a.qdim : ℂ) = _
  rw [h,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  simp only [step,ite_true,Bool.false_eq_true,ite_false,value_neg,value_letter,
    position_eq,Pi.zero_apply,sum_const_zero,zero_add,Fin.revPerm_apply,Fin.val_rev]
  rw [show n-(i.val+1)+1 = n-i.val by omega]

variable [Fintype (SimpleClass (W (.C n hn) k))]
local notation "B" => fusionBasedRingData (C := W (T) k) ℂ

theorem square_field : (B).globalFPField = ℚ⟮((V).qdim : ℂ)^2⟯ := by
  refine le_antisymm ((global_le_iff _).mpr ?_)
    (adjoin_simple_le_iff.mpr ((global_le_iff _).mp le_rfl _))
  let M := quantumModel (T) k
  let K := ℚ⟮((V).qdim : ℂ)^2⟯
  let D := dimensionSubcategory (C := W (T) k) ℂ K
  refine column_induction (fun _ => rfl) (by simp) ?_
  intro a b j hj ha
  have p := quantumModel_verlinde_finrank (T) k (V) a b
  dsimp only at p
  rw [vector_verlinde hn hk,ite_eq_left ⟨(true,j),hj⟩] at p
  have h : Module.finrank ℂ (M.line b ⟶ M.line (V) ⊗ M.line a) = 1 := by exact_mod_cast p.symm
  let X := M.line (V) ⊗ M.line a
  have m : D.property (X ⊗ X) := by
    unfold D X
    rw [dimensionSubcategory_iff,fusionFPDim_tensor,← sq,fusionFPDim_tensor,
      ← fusionFPDim_iso ℂ (M.repIso (V)),← fusionFPDim_iso ℂ (M.repIso a),
      quantumModel_fpDim,quantumModel_fpDim,Complex.ofReal_pow,Complex.ofReal_mul,mul_pow]
    exact K.mul_mem (mem_adjoin_simple_self ℚ _) ha
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.zero_lt_one.trans_eq h.symm)
  let : Simple (M.line b) := Simple.of_iso (M.repIso b).symm
  let := mono_of_nonzero_from_simple hf
  let := MultiringCategory.mono_tensorHom ℂ f f
  have g := (dimensionSubcategory_iff ℂ K _).mp (D.property.prop_of_mono (f ⊗ₘ f) m)
  rw [fusionFPDim_tensor,← sq,← fusionFPDim_iso ℂ (M.repIso b),quantumModel_fpDim,
    Complex.ofReal_pow] at g
  exact g

end CatLib.WZW.TypeC
