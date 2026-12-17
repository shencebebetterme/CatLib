/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:24:31 +08:00
-/
module

public import CatLib.Modular.WZW.Gaussian
public import CatLib.Modular.WZW.MinusculeOrbit
import CatLib.Modular.WZW.Verlinde

/-! # Opposition and the Weyl vector

The vacuum is fixed by charge conjugation. Thus the longest element
negates its shift ρ. On integral Dynkin coordinates, this identifies
evaluation of any reflection-invariant function at ρ and at −ρ.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)

theorem longest_weylVector :
    t.longest.val (t.weylVector : Fin t.rank → ℝ) = -(t.weylVector : Fin t.rank → ℝ) := by
  simpa only [t.charge_vacuum, Weight.shifted_vacuum] using
    t.charge_shifted 0 (Weight.vacuum t 0)

/-- Invariance on all unshifted Weyl orbits from invariance at simple reflections. -/
theorem orbit_invariance {α : Type*} (f : (Fin t.rank → ℤ) → α)
    (h : ∀ a i, f (a - (a i) • t.cartan i) = f a)
    {k : ℕ} (a : Weight t k) (x : a.Orbit) :
    f (t.dynkinCoordinates x.val) = f (fun i => (a.val i : ℤ)) := by
  refine a.orbit_induction (p := fun y =>
    f (t.dynkinCoordinates y.val) = f (fun i => (a.val i : ℤ))) ?_ ?_ x
  · exact congrArg f (t.dynkinCoordinates.apply_symm_apply _)
  intro i y ih
  have e : t.dynkinCoordinates (a.orbitReflect i y).val =
      t.dynkinCoordinates y.val - t.dynkinCoordinates y.val i • t.cartan i := by
    funext j
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using a.orbit_coord i y j
  rw [e, h, ih]

theorem weylVector_neg_invariance (f : (Fin t.rank → ℤ) → ℂ)
    (h : ∀ a i, f (a - (a i) • t.cartan i) = f a) :
    f (fun _ => -1) = f (fun _ => 1) := by
  let a : Weight t (t.level (fun _ => 1)) := ⟨fun _ => 1, le_rfl⟩
  let x : a.Orbit := ⟨a.translate t.longest, t.longest, rfl⟩
  have e : t.dynkinCoordinates x.val = fun _ => -1 := by
    funext i
    apply Int.cast_injective (α := ℝ)
    rw [t.dynkinCoordinates_apply]
    change t.levelForm.form (t.longest.val t.weylVector) (Pi.single i 1) = _
    rw [t.longest_weylVector, LinearMap.map_neg₂, t.weylVector_pairing, Int.cast_neg, Int.cast_one]
  rw [← e]
  exact t.orbit_invariance f h a x

end CatLib.WZW.DynkinType
