/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:48:06 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.SmallPentagon
public import CatLib.FusionCategory.GoodReduction.RectangularInverse

/-! # Existence of lifts over arbitrary small extensions

Lift the normalized forward matrices as arrays. Correct their pentagon
errors one direction at a time, then invert on the allowed path sets.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.Affine CatLib.Affine.ResidueKernel
set_option maxHeartbeats 650000

variable {I M S T k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing S] [CommRing T] [Field k]
    {π : S →+* T} {r : T →+* k}

theorem recoupling_ext {A B : N.Recoupling T} (h : A.F = B.F) (g : A.G = B.G) : A = B := by
  cases A
  cases B
  congr

private theorem section_preserving_constants (r : T →+* k) (hp : Function.Surjective π) :
    ∃ s : T → S, Function.RightInverse s π ∧ s 0 = 0 ∧ s 1 = 1 := by
  classical
  have h : (1 : T) ≠ 0 := by
    intro he
    have hh := congrArg r he
    simp at hh
  let s (a : T) := if a = 0 then 0 else if a = 1 then 1 else (hp a).choose
  refine ⟨s,?_,by simp [s],by simp [s,h]⟩
  intro a
  unfold s
  split_ifs with h₀ h₁
  · exact (map_zero π).trans h₀.symm
  · exact (map_one π).trans h₁.symm
  · exact (hp a).choose_spec

private theorem normalized_lift (s : T → S) (h₀ : s 0 = 0) (h₁ : s 1 = 1)
    (H : N.Recoupling T) (hn : Normalized N H.F) :
    Admissible N (mapTriple s H.F) ∧ Normalized N (mapTriple s H.F) := by
  constructor
  · intro a b c d x y h
    apply H.supportF a b c d x y
    intro e
    exact h (by simp [mapTriple,e,h₀])
  · constructor
    · intro a b c i hi q
      simp [mapTriple,hn.first a b c i hi q,apply_ite s,h₀,h₁]
    · intro a b c i hi q
      simp [mapTriple,hn.middle a b c i hi q,apply_ite s,h₀,h₁]

theorem lift_small (hk : ResidueKernel π (r.comp π)) (hp : Function.Surjective π)
    (H : N.Recoupling T) (hn : Normalized N H.F) (he : Exact N (H.map r).F) :
    ∃ A : N.Recoupling S, A.map π = H ∧ Normalized N A.F := by
  obtain ⟨s,hs,h₀,h₁⟩ := section_preserving_constants r hp
  let B := mapTriple s H.F
  obtain ⟨ha,hu⟩ := normalized_lift s h₀ h₁ H hn
  have hb : mapTriple π B = H.F := by
    funext a b c d p q
    exact hs _
  have hd : defect (mapTriple π B) = 0 := by
    rw [hb]
    funext a b c d e x y u t i j l p m n
    exact sub_eq_zero.mpr (H.pentagon a b c d e x y u t i j l p m n)
  have hh : mapTriple (r.comp π) B = (H.map r).F := congrArg (mapTriple r) hb
  obtain ⟨F,hF,hunit,hπ,hδ⟩ := correct hk B ha hu hd (by rw [hh];exact he)
  replace hπ := hπ.trans hb
  let L (a b c d : I) := N.leftValid a b c d
  let R (a b c d : I) := N.rightValid a b c d
  let X (a b c d : I) : Matrix (Path I M) (Path I M) S := Matrix.of (F a b c d)
  let Y (a b c d : I) : Matrix (Path I M) (Path I M) T := Matrix.of (fun i j => H.G a b c d j i)
  have hx (a b c d : I) : π.mapMatrix (X a b c d) = Matrix.of (H.F a b c d) :=
    congrArg (fun f : Triple I M T => Matrix.of (f a b c d)) hπ
  have invert (a b c d : I) := inverse_on_support hk s hs h₀ (L a b c d) (R a b c d)
    (X a b c d) (Y a b c d)
    (fun i j h => hF _ _ _ _ _ _ h) (fun i j h => (H.supportG _ _ _ _ _ _ h).symm)
    (by
      rw [hx]
      ext i j
      rw [Matrix.mul_apply,mask_apply]
      exact H.rows a b c d i j)
    (by
      rw [hx]
      ext i j
      rw [Matrix.mul_apply,mask_apply]
      exact H.columns a b c d i j)
  choose V hv hred hrow hcol using invert
  let A : N.Recoupling S := {
    F := F
    G a b c d i j := V a b c d j i
    supportF := hF
    supportG a b c d i j h := (hv a b c d j i h).symm
    rows a b c d i j := by
      have hh' := congrArg (fun U => U i j) (hrow a b c d)
      rw [Matrix.mul_apply,mask_apply] at hh'
      exact hh'
    columns a b c d i j := by
      have hh' := congrArg (fun U => U i j) (hcol a b c d)
      rw [Matrix.mul_apply,mask_apply] at hh'
      exact hh'
    triangle := hunit.middle
    pentagon a b c d e x y u t i j l p m n := sub_eq_zero.mp
      (congrArg (fun P : Quad I M S => P a b c d e x y u t i j l p m n) hδ) }
  refine ⟨A,recoupling_ext hπ ?_,hunit⟩
  funext a b c d i j
  exact congrArg (fun U => U j i) (hred a b c d)

end CatLib.FusionMultiplicity.PentagonCoordinates
