/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:41:28 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FilteredRotation
public import CatLib.FusionCategory.Frobenius.SimultaneousPotentials

/-! # The weight filtration is invariant under the whole ordered group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

variable [FiniteDimensional ℂ V]

structure Bounds (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ)
    (ρ : Representation ℂ (GroupOf r n) V) (f : FreePair) : Prop where
  coherent : Coherent (ordered r n) f
  weighted : WeightedWord κ p r f
  cont : PlaceContinuous κ.toRingHom ρ
  avoid : Avoids κ p ρ

namespace Bounds

variable {g h : GroupOf r n}

/-- Before proving splitting, both bounds give a filtration.
Once a pure frame is found, the same argument proves local splitting. -/
theorem rotated (w : Bounds κ p ρ f) (k : Framed ρ f U)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n)
    (l : Fixes (ordered r n) f a c g) (m : Fixes (ordered r n) f b d h)
    (e : h = rotation (ordered r n) f a b c d * g) :
    (∀ t, above (ρ h * U) t = above (ρ g * U) t) ∧
    (radial (ρ g * U) = 1 →
      (pair ρ ((ordered r n).t a c) ((ordered r n).t b d)).IsSemisimpleRepresentation ∧
        radial (ρ h * U) = 1) := by
  rw [e,map_mul,mul_assoc]
  apply filtered_rotation (((Group.isUnit g).map ρ).mul k.unit) w.cont w.avoid
    w.weighted (ordered_period ..) (ordered_period ..) (k.at_frame (by omega) (by omega) l)
  have t := k.at_frame (by omega) dn m
  rwa [e,map_mul,mul_assoc] at t

theorem interval (w : Bounds κ p ρ f) (k : Framed ρ f U)
    (ij : i ≤ j) (jn : j ≤ n) (z₀ : ℝ) :
    above (ρ (split (ordered r n) f 0 i j) * U) z₀ = above U z₀ := by
  by_cases z : i = 0
  · rw [z,w.coherent.same jn,map_one,one_mul]
  induction j,ij using Nat.le_induction with
  | base => rw [split_short (by omega),map_one,one_mul]
  | succ j ij ih =>
    by_cases t : i = j
    · rw [split_short (by omega),map_one,one_mul]
    have a := w.coherent.chain (show i < j by omega) jn
    have b := (w.rotated k (show 0 < i by omega) (show i < j by omega) (Nat.lt_succ_self j)
      jn (fixes_left (Nat.zero_le i) ij (by omega) jn)
      (w.coherent.fixes_right (Nat.zero_le i) ij (by omega) jn)
      (w.coherent.edge (Nat.zero_le i) ij (by omega) jn)).1 z₀
    rw [a.1,a.2] at b
    exact b.trans (ih (by omega))


open Regular
open Sphere

theorem generators (w : Bounds κ p ρ f) (k : Framed ρ f U)
    (t : ℝ) (g : Ordered r n) : ∀ v ∈ above U t, ρ (External.Companion.incl _ g) v ∈ above U t := by
  let P (g : Ordered r n) := ∀ v ∈ above U t, ρ (External.Companion.incl _ g) v ∈ above U t
  have mul {g h} (a : P g) (b : P h) : P (g*h) := by
    intro v d
    rw [map_mul,map_mul,End.mul_apply]
    exact a _ (b v d)
  let H : Subgroup (Ordered r n) := {
    carrier := {g | P g ∧ P g⁻¹}
    one_mem' := by simp [P]
    mul_mem' := fun a b => ⟨mul a.1 b.1,by rw [mul_inv_rev]; exact mul b.2 a.2⟩
    inv_mem' := fun a => ⟨a.2,by rw [inv_inv]; exact a.1⟩ }
  have b : H = ⊤ := by
    apply meridians
    intro i j ij jn
    have d := k.fixes i j ij jn
    let x := (ordered r n).t i j
    let R := ρ (split (ordered r n) f 0 i j) * U
    have y : Commute (ρ x⁻¹) R := by
      apply ((Group.isUnit x).map ρ).mul_right_inj.mp
      change ρ x * R = R * ρ x at d
      rw [← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul,
        ← mul_assoc,d,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
    have z (X : End ℂ V) (h : Commute X R) : ∀ v ∈ above U t, X v ∈ above U t := by
      intro v e
      rw [← w.interval k ij jn t] at e ⊢
      have c := congrArg (fun A : End ℂ V => A v) (Spectrum.commute (cutoff t) h.symm).eq
      change grade (cutoff t) R (X v) = X (grade (cutoff t) R v) at c
      exact mem_above.mpr (c.trans (congrArg X (mem_above.mp e)))
    change P _ ∧ P _
    unfold P
    rw [map_inv,← ordered_t]
    exact ⟨z _ d,z _ y⟩
  exact (show g ∈ H by rw [b]; trivial).1

theorem invariant (w : Bounds κ p ρ f) (k : Framed ρ f U)
    (X : imageAlgebra ρ) (t : ℝ) (v : V) (m : v ∈ above U t) :
    X.val v ∈ above U t := by
  have h : X.val ∈ (imageAlgebra ρ).toSubmodule := X.property
  rw [Regular.span,span_discrete w.cont] at h
  generalize X.val = A at h ⊢
  induction h using Submodule.span_induction with
  | mem A h => obtain ⟨g,rfl⟩ := h; exact w.generators k t g v m
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ a b => exact Submodule.add_mem _ a b
  | smul a _ _ b => exact Submodule.smul_mem _ a b

end Bounds

end Association

end CatLib.Frobenius.Growth
