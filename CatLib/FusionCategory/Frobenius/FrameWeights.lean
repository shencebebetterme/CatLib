/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:37:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InverseWeights

/-! # The two changes of tree and the regular representations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

open FusionMultiplicity.Rules.Slots

variable {J : Type} [Fintype J] [DecidableEq J] {L R : (Matrix J J ℂ)ˣ}
    {F G : Matrix J J ℂ} {ρ : FreePair →* Matrix J J ℂ}
    {ℓ p n : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}

namespace Regular

/-- A nonzero contracting eigenvector in the word algebra is the only
remaining obstruction to splitting the two regular representations. -/
def NoDecay (ρ : FreePair →* Matrix J J ℂ) (L : (Matrix J J ℂ)ˣ) : Prop :=
  ∀ X ∈ imageAlgebra ρ, ∀ z : ℂ, ‖z‖ < 1 → changeBasis L⁻¹ L⁻¹ X = z • X → X = 0

theorem upper {u : (End ℂ (imageAlgebra ρ))ˣ}
    (h : ∀ X, (u.val X).val = changeBasis L L X.val) (b : NoDecay ρ L) :
    UpperBound u.val := by
  intro z hz
  obtain ⟨X,e⟩ := ((root_iff _ _).mp hz).exists_hasEigenvector
  by_contra! m
  have nz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans m)
  have a : changeBasis L L X.val = z • X.val :=
    (h _).symm.trans (congrArg Subtype.val e.apply_eq_smul)
  exact e.2 (Subtype.ext (b _ X.property _ (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ m)
    (opposite nz a)))

theorem two_frames (w : WeightedWord κ p n f) (c : PlaceContinuous κ.toRingHom ρ)
    (a : Avoids κ p (lhs ρ)) (b : Avoids κ p (rhs ρ))
    (t : ρ first ^ n = 1) (r : ρ second ^ n = 1)
    (x : Commute L.val (ρ first)) (y : Commute (ρ f * L.val) (ρ second))
    (i : changeBasis L R F = ρ f⁻¹ * F) (j : changeBasis R L G = G * ρ f) :
    BoundedWeights L⁻¹ R⁻¹ F ∧ BoundedWeights R⁻¹ L⁻¹ G ∧
      (NoDecay ρ L → (lhs ρ).IsSemisimpleRepresentation ∧
        (rhs ρ).IsSemisimpleRepresentation) := by
  obtain ⟨u,h,l,d,s⟩ := bounds w c a b t r x y
  let A := (LinearMap.mulRight ℂ F).comp (imageAlgebra ρ).val.toLinearMap
  let B := (LinearMap.mulLeft ℂ G).comp (imageAlgebra ρ).val.toLinearMap
  have fwd (v) : A ((rhs ρ f * u.val) v) = changeBasis L R (A v) := by
    change (rhs ρ f (u.val v)).val * F = changeBasis L R (v.val * F)
    rw [right_apply,h,mul_assoc,← i,changeBasis_comp]
  have rev (v) : B ((lhs ρ f * u.val) v) = changeBasis R L (B v) := by
    change G * (lhs ρ f (u.val v)).val = changeBasis R L (G * v.val)
    rw [left_apply,h,← mul_assoc,← j,changeBasis_comp]
  have q := lower_image d A fwd 1
  have z := lower_image l B rev 1
  rw [show A 1 = F from one_mul _] at q
  rw [show B 1 = G from mul_one _] at z
  exact ⟨q,z,fun v => s (upper h v)⟩

theorem right_commutes {Y : Matrix J J ℂ} (h : Commute R.val Y)
    (i : changeBasis L R F = ρ f⁻¹ * F) (j : changeBasis R L G = G * ρ f) :
    Commute (ρ f * L.val) (F * Y * G) := by
  have a : ρ f * L.val * F = F * R.val := by
    rw [mul_assoc,← changeBasis_intertwines L R,i,← mul_assoc,← mul_assoc,
      ← map_mul,mul_inv_cancel,map_one,one_mul]
  have b : G * (ρ f * L.val) = R.val * G := by
    rw [← mul_assoc,← j,changeBasis_intertwines]
  show _ * _ = _ * _
  rw [mul_assoc (F * Y),b,← mul_assoc,← mul_assoc,a,mul_assoc F R.val,h.eq,mul_assoc,
    mul_assoc,mul_assoc]

end Regular


end CatLib.Frobenius.Growth
