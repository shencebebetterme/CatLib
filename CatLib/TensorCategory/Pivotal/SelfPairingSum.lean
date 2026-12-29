/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:36:11 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SelfPairingTrace
import CatLib.CategoryTheory.ExactPairingBiproduct

/-! # Self-pairing traces of multiplicity-free sums

For pairwise nonisomorphic self-dual simples, every endomorphism of
their sum acts diagonally. The comparison between any two self-pairings
can therefore pass from one leg of the diagonal cup to the other, so
the common trace is the sum of the individual traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.SelfPairing
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] {J : Type*} [Fintype J] (x : J → C) [HasBiproduct x]
  [∀ i, Simple (x i)] (sep : ∀ i j, Nonempty (x i ≅ x j) → i = j)

local notation "Y" => ⨁ x
local notation "ι" => biproduct.ι x
local notation "π" => biproduct.π x

include sep in
omit [Fintype J] in
private theorem diagonal (f : (Y) ⟶ (Y)) (i : J) :
    ∃ c : k, ι i ≫ f = c • ι i := by
  obtain ⟨c,h⟩ := exists_smul_id_eq (split_of_isAlgClosed C k (x i)) (ι i ≫ f ≫ π i)
  refine ⟨c,biproduct.hom_ext _ _ fun j => ?_⟩
  rw [Category.assoc,Linear.smul_comp]
  by_cases e : i = j
  · subst j
    rw [biproduct.ι_π_self,h]
  rw [biproduct.ι_π_ne x e,smul_zero]
  by_contra ne
  let := isIso_of_hom_simple ne
  exact e (sep i j ⟨asIso (ι i ≫ f ≫ π j)⟩)

include sep in
theorem trace_biproduct (r : ∀ i, ExactPairing (x i) (x i)) (p : ExactPairing (Y) (Y)) :
    pairingTrace k p p = ∑ i, pairingTrace k (r i) (r i) := by
  let := r
  let q := exactPairingOfDecomposition (ι) (π) (ι) (π)
    (biproduct.ι_π_self x) (fun _ _ h => biproduct.ι_π_ne x h) biproduct.total
    (biproduct.ι_π_self x) (fun _ _ h => biproduct.ι_π_ne x h) biproduct.total
  have cup : q.coevaluation' = ∑ i, (r i).coevaluation' ≫ (ι i ⊗ₘ ι i) := by
    simp only [tensorHom_def]
    rfl
  have cap : q.evaluation' = ∑ i, (π i ⊗ₘ π i) ≫ (r i).evaluation' := by
    simp only [tensorHom_def,Category.assoc]
    rfl
  have exchange (f : (Y) ⟶ (Y)) :
      q.coevaluation' ≫ (Y) ◁ f = q.coevaluation' ≫ f ▷ (Y) := by
    rw [cup,Preadditive.sum_comp,Preadditive.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨c,h⟩ := diagonal k x sep f i
    rw [Category.assoc,Category.assoc,← tensorHom_id,← id_tensorHom,
      tensorHom_comp_tensorHom,tensorHom_comp_tensorHom,h,Category.comp_id]
    simp [tensorHom_def]
  apply (pairingTrace_eq_iff _ _ _ _).mpr
  rw [← rightDualIso_coevaluation q p,exchange,Category.assoc,rightDualIso_evaluation,
    cup,cap,Preadditive.sum_comp,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · rw [Category.assoc,tensorHom_comp_tensorHom_assoc,biproduct.ι_π_self,id_tensorHom_id,
      Category.id_comp,pairingTrace_asHom k]
  · intro j _ hj
    rw [Category.assoc,tensorHom_comp_tensorHom_assoc,biproduct.ι_π_ne x (Ne.symm hj)]
    simp
  · intro h
    exact (h (Finset.mem_univ _)).elim

end CatLib.SelfPairing
