/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:35:44 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordAlgebra
public import CatLib.FusionCategory.Frobenius.ChannelWeights

/-! # Weight bounds on left and right translations of the word algebra -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

variable {A : Type} [Ring A] [Algebra ℂ A] {ρ : FreePair →* A}
    {ℓ p n : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}

open FusionMultiplicity.Rules.Slots

namespace Regular
variable {f : FreePair} {L : Aˣ}

def conjugation (L : Aˣ) : A →ₐ[ℂ] A where
  toFun := changeBasis L L
  map_one' := by simp [changeBasis]
  map_mul' a b := (changeBasis_comp _ _ _ _ _).symm
  map_zero' := by simp [changeBasis]
  map_add' _ _ := by simp [changeBasis,mul_add,add_mul]
  commutes' c := changeBasis_fix L _ (Algebra.commutes c L.val).symm

theorem conjugation_inv {g h : FreePair} (e : conjugation L (ρ g) = ρ h) :
    conjugation L (ρ g⁻¹) = ρ h⁻¹ := by
  apply ((Group.isUnit h).map ρ).mul_right_inj.mp
  rw [← map_mul,mul_inv_cancel,map_one,← e,← map_mul,← map_mul,mul_inv_cancel,map_one,map_one]

variable [FiniteDimensional ℂ A]

theorem restrict (c : PlaceContinuous κ.toRingHom ρ)
    (x : Commute L.val (ρ first)) (y : Commute (ρ f * L.val) (ρ second)) :
    ∃ u : (End ℂ (imageAlgebra ρ))ˣ,
      (∀ X, (u.val X).val = changeBasis L L X.val) ∧
      conjugation L (ρ first) = ρ first ∧
      conjugation L (ρ second) = ρ (f⁻¹ * second * f) := by
  have i : conjugation L (ρ first) = ρ first := changeBasis_fix L _ x
  have j : conjugation L (ρ second) = ρ (f⁻¹ * second * f) := by
    apply ((Group.isUnit f).map ρ).mul_right_inj.mp
    change ρ f * (L.val * ρ second * L.inv) = _
    rw [← map_mul,← mul_assoc,← mul_assoc,y.eq,mul_assoc,mul_assoc,L.val_inv,mul_one,
      ← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,map_mul]
  have m : imageAlgebra ρ ≤ (imageAlgebra ρ).comap (conjugation L) := by
    apply generated c
    · exact (show conjugation L (ρ first) ∈ imageAlgebra ρ by rw [i]; exact mem _ _)
    · exact (show conjugation L (ρ second) ∈ imageAlgebra ρ by rw [j]; exact mem _ _)
  let w : End ℂ (imageAlgebra ρ) := ((conjugation L).toLinearMap.comp
    (imageAlgebra ρ).val.toLinearMap).codRestrict (imageAlgebra ρ).toSubmodule fun X => m X.property
  have k : Injective w := by
    intro X Y e
    apply Subtype.ext
    have a : changeBasis L L X.val = changeBasis L L Y.val := congrArg Subtype.val e
    have b := congrArg (changeBasis L⁻¹ L⁻¹) a
    rwa [← changeBasis_mul,← changeBasis_mul,inv_mul_cancel,changeBasis_one,changeBasis_one] at b
  obtain ⟨u,rfl'⟩ := (End.isUnit_iff w).mpr ⟨k,LinearMap.surjective_of_injective k⟩
  exact ⟨u,fun X => by rw [rfl']; rfl,i,j⟩

variable {u : (End ℂ (imageAlgebra ρ))ˣ}

omit [FiniteDimensional ℂ A] in
theorem intertwines (h : ∀ X, (u.val X).val = changeBasis L L X.val)
    {g a : FreePair} (e : conjugation L (ρ g) = ρ a) :
    u.val * lhs ρ g = lhs ρ a * u.val ∧ u.val * rhs ρ g = rhs ρ a * u.val := by
  constructor
  · ext X : 1
    apply Subtype.ext
    rw [End.mul_apply,End.mul_apply,h,left_apply,left_apply,h]
    exact (map_mul (conjugation L) _ X.val).trans (by rw [e]; rfl)
  ext X : 1
  apply Subtype.ext
  rw [End.mul_apply,End.mul_apply,h,right_apply,right_apply,h]
  exact (map_mul (conjugation L) X.val _).trans (by rw [conjugation_inv e]; rfl)

theorem bounds (w : WeightedWord κ p n f) (c : PlaceContinuous κ.toRingHom ρ)
    (a : Avoids κ p (lhs ρ)) (b : Avoids κ p (rhs ρ))
    (t : ρ first ^ n = 1) (r : ρ second ^ n = 1)
    (x : Commute L.val (ρ first)) (y : Commute (ρ f * L.val) (ρ second)) :
    ∃ u : (End ℂ (imageAlgebra ρ))ˣ,
      (∀ X, (u.val X).val = changeBasis L L X.val) ∧
      LowerBound (lhs ρ f * u.val) ∧ LowerBound (rhs ρ f * u.val) ∧
      (UpperBound u.val → (lhs ρ).IsSemisimpleRepresentation ∧
        (rhs ρ).IsSemisimpleRepresentation) := by
  obtain ⟨u,h,i,j⟩ := restrict c x y
  have z : u.val 1 = 1 := Subtype.ext ((h 1).trans (map_one (conjugation L)))
  obtain ⟨i₁,i₂⟩ := intertwines h i
  obtain ⟨j₁,j₂⟩ := intertwines h j
  obtain ⟨_,l,s⟩ := w _ _ _ u (left_continuous c) a (left_spanning ρ) z
    (left_order t) (left_order r) i₁ j₁
  obtain ⟨_,d,k⟩ := w _ _ _ u (right_continuous c) b (right_spanning ρ) z
    (right_order t) (right_order r) i₂ j₂
  exact ⟨u,h,l,d,fun e => ⟨s e,k e⟩⟩

end Regular


end CatLib.Frobenius.Growth
