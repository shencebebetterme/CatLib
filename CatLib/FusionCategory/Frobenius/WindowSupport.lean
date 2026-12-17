/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:15:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WindowKernel

/-! # Fixed vectors on a set containing six consecutive marks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem fixed_zero
    {a b c d e f : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) (ef : Gap e f)
    {P : S → Prop} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f)
    {u : B × ℂ} (fix : ∀ i j, P i → P j → F i j u = 0)
    {t : S → ℂ} (eq : (∑ k, t k • v k) = u) (h : t c = 0 ∨ t d = 0) :
    ∀ i, P i → t i = 0 := by
  have a₁ := ab.lt
  have b₁ := bc.lt
  have d₁ := de.lt
  have e₁ := ef.lt
  have rev (i j : S) (hit : F i j (v j) ≠ 0) : F j i (v j) ≠ 0 := by
    rwa [w.rules.symm j i]
  have both : t c = 0 ∧ t d = 0 := by
    rcases h with z|z
    · have za := w.propagate eq (fix _ _ ha hc) (w.short ab bc).1 z
      exact ⟨z,w.bridge eq (extension_left w.ok a₁ bc cd d₁ ef) (rev _ _ (w.short bc cd).2)
        (fix _ _ hd hb) (fix _ _ hd ha) za⟩
    have zf := w.propagate eq (fix _ _ hf hd) (rev _ _ (w.short de ef).2) z
    exact ⟨w.bridge eq (extension_right w.ok ab b₁ cd de e₁) (w.short cd de).1
      (fix _ _ hc he) (fix _ _ hc hf) zf,z⟩
  intro i hi
  by_cases z : i = c ∨ i = d
  · grind
  obtain ⟨j,rfl|rfl,hit⟩ := w.reaches i cd (by grind) (by grind)
  · exact w.propagate eq (fix _ _ hi hc) hit both.1
  exact w.propagate eq (fix _ _ hi hd) hit both.2

/-- At the dimension threshold the common fixed vectors supported off
a window are precisely combinations of the primitives outside the set. -/
theorem fixed_expansion (size : 6 ≤ S.card) (dim : finrank ℂ B + 1 ≤ S.card)
    {a b c d e f : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) (ef : Gap e f)
    {P : S → Prop} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) (hf : P f)
    {u : B × ℂ} (fix : ∀ i j, P i → P j → F i j u = 0) :
    ∃ t : S → ℂ, (∑ k, t k • v k) = u ∧ ∀ i, P i → t i = 0 := by
  have a₁ := ab.lt
  have b₁ := bc.lt
  have c₁ := cd.lt
  have d₁ := de.lt
  have e₁ := ef.lt
  have start : ∃ t : S → ℂ, (∑ k, t k • v k) = u ∧ (t c = 0 ∨ t d = 0) := by
    by_cases h : Thin (F a d)
    · by_cases j : Thin (F b d)
      · by_cases k : Thin (F c e)
        · obtain ⟨t,eq,z,_⟩ := w.expand_kernel size dim (show c ≠ f by grind)
            (w.obstruction ab bc cd de ef h j k) (fix _ _ hc hf)
          exact ⟨t,eq,.inl z⟩
        obtain ⟨t,eq,z,_⟩ := w.expand_kernel size dim (by grind) k (fix _ _ hc he)
        exact ⟨t,eq,.inl z⟩
      obtain ⟨t,eq,_,z⟩ := w.expand_kernel size dim (by grind) j (fix _ _ hb hd)
      exact ⟨t,eq,.inr z⟩
    obtain ⟨t,eq,_,z⟩ := w.expand_kernel size dim (by grind) h (fix _ _ ha hd)
    exact ⟨t,eq,.inr z⟩
  obtain ⟨t,eq,h⟩ := start
  exact ⟨t,eq,w.fixed_zero ab bc cd de ef ha hb hc hd he hf fix eq h⟩

theorem endpoint_line (size : 6 ≤ S.card) (dim : finrank ℂ B + 1 ≤ S.card)
    {a b c d e f : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d) (de : Gap d e) (ef : Gap e f)
    {i m j : S} (im : i ≠ m)
    (outside : ∀ k, k = a ∨ k = b ∨ k = c ∨ k = d ∨ k = e ∨ k = f → k ≠ i ∧ k ≠ m)
    (sep : ∀ k l, k ≠ i → k ≠ m → l ≠ i → l ≠ m → Separated k l i j) :
    ∃ t : ℂ, F i j (v i) = t • (v i - v m) := by
  let P (k : S) := k ≠ i ∧ k ≠ m
  have fix (k l) (hk : P k) (hl : P l) : F k l (F i j (v i)) = 0 := by
    have comm : Commute (F k l) (F i j) :=
      (((commute_of_separated w.ok (sep k l hk.1 hk.2 hl.1 hl.2)).map (homogeneous β)).sub_left
        (Commute.one_left _)).sub_right (Commute.one_right _)
    rw [← End.mul_apply,comm.eq,End.mul_apply,w.support k l i hk.1.symm hl.1.symm,map_zero]
  obtain ⟨t,eq,zero⟩ := w.fixed_expansion size dim ab bc cd de ef
    (outside a (by simp)) (outside b (by simp)) (outside c (by simp))
    (outside d (by simp)) (outside e (by simp)) (outside f (by simp)) fix
  rw [← Finset.sum_subset (s₁ := {i,m}) (Finset.subset_univ _) (by
    intro k _ h
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    rw [zero k h,zero_smul]),Finset.sum_pair im] at eq
  have last := congrArg Prod.snd eq
  change t i • (1 : ℂ) + t m • (1 : ℂ) = 1 - 1 at last
  simp only [smul_eq_mul,mul_one,sub_self] at last
  refine ⟨t i,?_⟩
  rw [← eq,eq_neg_of_add_eq_zero_right last,neg_smul,smul_sub,sub_eq_add_neg]

end WindowWitness
end CatLib.Frobenius.External.Chord
