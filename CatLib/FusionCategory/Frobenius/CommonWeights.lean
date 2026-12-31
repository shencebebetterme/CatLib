/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:38:36 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalTransport

/-! # Common weights at all interval frames -/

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

structure Controls (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ)
    (ρ : Representation ℂ (GroupOf r n) V) (f : FreePair) : Prop where
  coherent : Coherent (ordered r n) f
  weighted : WeightedWord κ p r f
  cont : PlaceContinuous κ.toRingHom ρ
  avoid : Avoids κ p ρ
  pairs : Pairs ρ

omit [FiniteDimensional ℂ V] in
theorem Testing.controls (t : Testing κ p r n D f σ)
    (l : PlaceContinuous κ.toRingHom ρ) (av : Avoids κ p ρ) (s : Pairs ρ) :
    Controls κ p ρ f := ⟨t.coherent,t.weighted,l,av,s⟩

namespace Controls

variable {g h : GroupOf r n}

theorem adjacent (w : Controls κ p ρ f) (k : Framed ρ f U)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n)
    (l : Fixes (ordered r n) f a c g) (m : Fixes (ordered r n) f b d h)
    (e : h = rotation (ordered r n) f a b c d * g) :
    radial (ρ h * U) = radial (ρ g * U) := by
  rw [e,map_mul,mul_assoc]
  apply transfer (((Group.isUnit g).map ρ).mul k.unit) w.cont w.avoid
    (w.pairs ab bc cd dn) w.weighted (ordered_period ..) (ordered_period ..)
    (k.at_frame (by omega) (by omega) l)
  have t := k.at_frame (by omega) dn m
  rwa [e,map_mul,mul_assoc] at t

theorem interval (w : Controls κ p ρ f) (k : Framed ρ f U)
    (ij : i ≤ j) (jn : j ≤ n) :
    radial (ρ (split (ordered r n) f 0 i j) * U) = radial U := by
  by_cases z : i = 0
  · rw [z,w.coherent.same jn,map_one,one_mul]
  induction j,ij using Nat.le_induction with
  | base => rw [split_short (by omega),map_one,one_mul]
  | succ j ij ih =>
    by_cases t : i = j
    · rw [split_short (by omega),map_one,one_mul]
    have a := w.coherent.chain (show i < j by omega) jn
    have b := w.adjacent k (show 0 < i by omega) (show i < j by omega) (Nat.lt_succ_self j)
      jn (fixes_left (Nat.zero_le i) ij (by omega) jn)
      (w.coherent.fixes_right (Nat.zero_le i) ij (by omega) jn)
      (w.coherent.edge (Nat.zero_le i) ij (by omega) jn)
    rw [a.1,a.2] at b
    exact b.trans (ih (by omega))

theorem normal (w : Controls κ p ρ f) (k : Framed ρ f U) :
    ∃ L : End ℂ V, Framed ρ f L ∧ radial L = 1 := by
  obtain ⟨A,e⟩ := radial_unit k.unit
  have h : A.inv * radial U = 1 := by rw [← e,A.inv_val]
  refine ⟨U * A.inv,⟨k.unit.mul A⁻¹.isUnit,?_⟩,Spectrum.normalize k.unit h⟩
  intro i j ij jn
  have d := k.fixes i j ij jn
  have q : Commute (radial U) (ρ ((ordered r n).t i j)) := by
    rw [← w.interval k ij jn]
    exact Spectrum.commute _ d.symm
  rw [← mul_assoc]
  apply d.mul_right
  apply A.mul_right_inj.mp
  rw [← mul_assoc, e,q.eq,← e,mul_assoc,A.val_inv,mul_one,← mul_assoc,A.val_inv,one_mul]

end Controls

end Association

end CatLib.Frobenius.Growth
