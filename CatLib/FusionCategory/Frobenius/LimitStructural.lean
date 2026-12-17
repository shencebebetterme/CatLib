/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:29:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitBraid
public import CatLib.FusionCategory.Frobenius.VacuumCorrection
public import CatLib.FusionCategory.Frobenius.Specializes

/-! # One gauge for all normalized simple structural data

Combine rigidity of the fusion point with the finite choices for
braidings. Then correct by scalar maps on the simple lines to realize
the vacuum characters and their inverses. Unit vertices are fixed by
normalization, and twists and fixed duality coefficients are constants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.UltraLimit
open CategoryTheory Filter FusionMultiplicity FusionMultiplicity.Rules BraidCoordinates Vacuum
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k ι J : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (U : Ultrafilter ι) (w : AbsoluteValue k ℝ≥0)

omit [CharZero k] in
theorem limit_vacuum (P : N.RigidForm k) (g : ι → N.VertexGauge k)
    (u : N.VertexGauge (FieldLimit U w))
    (hf : ∀ a, Specializes U w (fun i => coeff P (g i • P.data) a)
      (coeff P (u • P.data.map (incl U w)) a))
    (hv : ∀ a, ∃ C, ∀ᶠ i in U, w (entry P a (g i)) ≤ C)
    (hi : ∀ a, ∃ C, ∀ᶠ i in U, w (entry P a (g i)⁻¹) ≤ C) :
    ∃ s : LineScales N (FieldLimit U w), ∀ a,
      Specializes U w (fun i => entry P a (g i)) (entry P a (u * s.gauge)) ∧
      Specializes U w (fun i => entry P a (g i)⁻¹) (entry P a (u * s.gauge)⁻¹) := by
  let := closed U w
  choose t ht ht' using fun a => Specializes.unit_limit (U := U) (w := w)
    (fun i => Vacuum.char P k a (g i)) (hv a) (hi a)
  have h1 : t N.unit = 1 := by
    apply Units.ext
    apply (ht N.unit).unique
    simpa only [char_unit,Units.val_one] using (Specializes.one (U := U) (w := w))
  have he (a : I) : coeff P (u • P.data.map (incl U w)) a * (t (P.dual a)).val =
      (t a).val * incl U w (coeff P P.data a) := by
    apply ((hf a).mul (ht (P.dual a))).unique
    apply ((ht a).mul (Specializes.constant U w (coeff P P.data a))).congr
    exact Eventually.of_forall fun i => (transform P P.data a (g i)).symm
  obtain ⟨s,hs⟩ := correction P (incl U w) u t h1 he
  refine ⟨s,fun a => ?_⟩
  exact ⟨by have h := ht a; rw [← hs a] at h; exact h,
    by have h := ht' a; rw [← hs a] at h; exact h⟩

theorem limit_structural [Finite J] (P : N.RigidForm k) (B : J → BraidedCategory P.Space)
    (g : ι → N.VertexGauge k)
    (hv : ∀ a, ∃ C, ∀ᶠ i in U, w (entry P a (g i)) ≤ C)
    (hi : ∀ a, ∃ C, ∀ᶠ i in U, w (entry P a (g i)⁻¹) ≤ C)
    (hf : ∀ a b c d x y, ∃ C, ∀ᶠ i in U, w ((g i • P.data).F a b c d x y) ≤ C)
    (hg : ∀ a b c d x y, ∃ C, ∀ᶠ i in U, w ((g i • P.data).G a b c d x y) ≤ C)
    (hb : ∀ j p, ∃ C, ∀ᶠ i in U, w ((data N).act (g i) (braid P.data (B j)) p) ≤ C) :
    ∃ u : N.VertexGauge (FieldLimit U w),
      (∀ a, Specializes U w (fun i => entry P a (g i)) (entry P a u) ∧
        Specializes U w (fun i => entry P a (g i)⁻¹) (entry P a u⁻¹)) ∧
      (∀ j p, Specializes U w (fun i => (data N).act (g i) (braid P.data (B j)) p)
        ((data N).act u (incl U w ∘ braid P.data (B j)) p)) ∧
      (∀ a b c d x y, Specializes U w (fun i => (g i • P.data).F a b c d x y)
        ((u • P.data.map (incl U w)).F a b c d x y)) ∧
      (∀ a b c d x y, Specializes U w (fun i => (g i • P.data).G a b c d x y)
        ((u • P.data.map (incl U w)).G a b c d x y)) := by
  obtain ⟨u,hu,hf',hg'⟩ := limit_braid U w P B g hf hg hb
  obtain ⟨s,hs⟩ := limit_vacuum U w P g u
    (fun a => hf' a (P.dual a) a a N.vacuum N.vacuum) hv hi
  refine ⟨u * s.gauge, hs, ?_, ?_, ?_⟩
  · intro j p
    rw [GaugeData.mul,s.braid_map]
    exact hu j p
  · rw [mul_smul,s.recoupling]
    exact hf'
  · rw [mul_smul,s.recoupling]
    exact hg'

end CatLib.Frobenius.UltraLimit
