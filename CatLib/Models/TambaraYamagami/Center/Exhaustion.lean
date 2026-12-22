/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 19:21:45 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Center.Distinct
public import CatLib.Models.TambaraYamagami.CategoricalDimension
public import CatLib.FusionCategory.Center.FPDimension

/-! # The three families exhaust the simple objects of the center -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Double
open Label CategoryTheory Bicharacter Lens FusionCenter
open scoped Classical
attribute [local instance] Bicharacter.refinementCount centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {A : Type} [AddCommGroup A] [LinearOrder A] [Fintype A]
    (χ : A → A → ℂˣ) (τ : ℂ) [IsParameterPair χ τ]
local notation "C" => Category χ τ
local notation "N" => (Fintype.card A : ℝ)

def weight : Labels χ → ℝ
  | .inl _ => 1
  | .inr (.inl _) => 2
  | .inr (.inr _) => Real.sqrt (Fintype.card A)

theorem fpDim (l : Labels χ) : fusionFPDim ℂ (obj χ τ l) = weight χ l := by
  let F := Center.forget (C)
  rw [← fusionFPDim_map ℂ F (fun X Y => (Functor.Monoidal.μIso _ X Y).symm)
    (Functor.Monoidal.εIso _).symm,fpDim_eq_sum]
  have r (i : Label A) : Module.finrank ℂ (FusionChannels.Fiber (F.obj (obj χ τ l)) i) =
      if i ∈ (crossing χ τ l).support then 1 else 0 :=
    GradedVec.supportedLines_finrank ℂ _ (Set.toFinite _) _
  simp_rw [r]
  rcases l with ⟨a,b⟩|⟨⟨a,b⟩,h⟩|⟨q,b⟩
  · simp [support_single,weight]
  · change a < b at h
    simp only [support_pair,Set.mem_insert_iff,Set.mem_singleton_iff,Label.grp.injEq]
    have split (x : A) : ((if x = a ∨ x = b then 1 else 0 : ℕ) : ℝ) =
        (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
      by_cases e : x = a
      · simp [e,h.ne]
      · simp [e]
    simp [split,Finset.sum_add_distrib,weight]
    norm_num
  · simp [support_defect,weight]

include τ in
theorem mass : (∑ l : Labels χ, weight χ l ^ 2) = (2 * (N))^2 := by
  have t : 2 * (N) + (∑ _ : {p : A × A // p.1 < p.2}, (4 : ℝ)) = 2 * ((N) * (N)) := by
    have r := triangular (fun _ _ : A => 1) (by intros; rfl)
    simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at r ⊢
    rw [mul_comm 2 (N)]
    exact_mod_cast r
  have card : Fintype.card (Refinements χ) = Fintype.card A :=
    (Fintype.card_congr (parameters χ (Classical.indefiniteDescription _ (exists_refinement χ)))).symm
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,weight,one_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),show (2 : ℝ)^2 = 4 by norm_num]
  rw [← add_assoc]
  have two : (∑ _ : A, ∑ _ : Bool, (1 : ℝ)) = 2*(N) := by simp [mul_comm]
  rw [two,t]
  simp [card]
  ring

theorem label_surjective : Function.Surjective (label χ τ) := by
  let := SimpleClass.fintype ℂ (Center (C))
  let w (i : SimpleClass (Center (C))) := fusionFPDim ℂ i.rep ^ 2
  have pos (i) : 0 < w i := sq_pos_of_pos (fusionFPDim_rep_pos ℂ _)
  let E : Labels χ ↪ SimpleClass (Center (C)) := ⟨label χ τ,label_injective χ τ⟩
  let S := Finset.univ.map E
  have total : (∑ i ∈ S, w i) = ∑ i, w i := by
    have e (l) : w (E l) = weight χ l ^ 2 :=
      congrArg (· ^ 2) ((fusionFPDim_iso ℂ (SimpleClass.repOfIso (obj χ τ l))).trans (fpDim χ τ l))
    rw [Finset.sum_map]
    simp_rw [e]
    have full := fusionGlobalFPDim_numbering ℂ (Equiv.refl (SimpleClass (Center (C))))
    rw [globalFPDim_center,globalFPDim] at full
    exact (mass χ τ).trans full
  intro i
  have hi : i ∈ S := by
    by_contra n
    exact (Finset.sum_lt_sum_of_subset (f := w) (Finset.subset_univ S) (Finset.mem_univ i)
      n (pos i) (fun j _ _ => (pos j).le)).ne total
  obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp hi
  exact ⟨l,rfl⟩

def labels : Labels χ ≃ SimpleClass (Center (C)) :=
  Equiv.ofBijective _ ⟨label_injective χ τ,label_surjective χ τ⟩

end CatLib.TambaraYamagami.Double
