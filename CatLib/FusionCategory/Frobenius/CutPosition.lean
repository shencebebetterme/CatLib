/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 12:16:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CutTranslate

/-! # Translating every cut to put the last one at the end of the word -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk.Cuts
open ArtinBraid Intervals Sphere BraidPadding ColoredBraid Boundary
open groupCohomology TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I : Type*} {n : ℕ} (r : ℕ) (w : Fin n → I) (a : GroupOn n)


theorem translate (S : Finset ℕ) (t : ℕ) (h : ∀ i ∈ S, i+t ≤ n) :
    moving r w (a * (rotation n ^ t)⁻¹) (S.image (·+t)) = moving r w a S := by
  apply le_antisymm
  · rw [moving_le]
    intro i hi j hj hij
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    rw [shift_loop r w a x y t (by omega) (h y hy)]
    exact (moving_le r w a S _).mp le_rfl _ hx _ hy (by omega)
  · rw [moving_le]
    intro i hi j hj hij
    rw [← shift_loop r w a i j t hij (h j hj)]
    exact (moving_le r w _ _ _).mp le_rfl _ (Finset.mem_image_of_mem _ hi)
      _ (Finset.mem_image_of_mem _ hj) (by omega)

theorem last_cut_card (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n) (ne : S.Nonempty) :
    ∃ (a' : GroupOn n) (T : Finset ℕ), n ∈ T ∧ T ⊆ Finset.Icc 1 n ∧
      T.card ≤ S.card ∧ moving r w a S = moving r w a' T := by
  let t := n - S.max' ne
  have h : S.max' ne ≤ n := (Finset.mem_Icc.mp (ok (S.max'_mem ne))).2
  have le (i) (hi : i ∈ S) : i + t ≤ n := by
    have := S.le_max' i hi
    omega
  refine ⟨_,_,Finset.mem_image.mpr ⟨_,S.max'_mem ne,Nat.add_sub_of_le h⟩,?_,
    Finset.card_image_le,(translate r w a S t le).symm⟩
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (ok hi)).1.trans (Nat.le_add_right _ _),le i hi⟩

theorem last_cut (S : Finset ℕ) (ok : S ⊆ Finset.Icc 1 n) (ne : S.Nonempty) :
    ∃ (a' : GroupOn n) (T : Finset ℕ), n ∈ T ∧ T ⊆ Finset.Icc 1 n ∧
      moving r w a S = moving r w a' T := by
  obtain ⟨b,T,h,k,_,e⟩ := last_cut_card r w a S ok ne
  exact ⟨b,T,h,k,e⟩

end CatLib.Frobenius.Disk.Cuts
