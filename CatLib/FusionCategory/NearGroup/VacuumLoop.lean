/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:30:48 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Dimension

/-! # The signed vacuum coefficient in a rigid near-group recoupling -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {I M G : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] [Fintype G] {N : Rules I M} (S : NearGroup N G)
set_option quotPrecheck false
local notation "Ξ" => S.star

/-- Pivotal dimensions compute the vacuum norm without assuming positivity. -/
theorem dimension_of_form (P : N.RigidForm ℂ) (self : P.dual Ξ = Ξ) :
    ∃ δ : ℂ, δ ^ 2 = (Fintype.card M : ℂ) * δ + (Fintype.card G : ℂ) ∧
      (P.inverseNorm Ξ)⁻¹ = δ ^ 2 := by
  let := P.rigid
  let := P.fusion
  let := Fintype.ofEquiv I P.data.lineClasses
  obtain ⟨p,_⟩ := (S.near_integral P.data).spherical_and_pseudoUnitary_conjugate.1
  let δ := pivotalDimension ℂ p (P.data.lineClasses Ξ).rep
  let Y := P.line Ξ
  let sy : Simple Y := GradedVec.simple_line ℂ Ξ
  have dy : pivotalDimension ℂ p Y = δ :=
    (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := P.Space)).symm
      (pivotalDimension_iso p (SimpleClass.repOfIso Y))).symm
  have dual : (Yᘁ : P.Space) ≅ Y :=
    rightDualIso HasRightDual.exact (P.pairing Ξ Ξ self.symm)
  have dd : pivotalDimension ℂ p (Yᘁ : P.Space) = δ :=
    (congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := P.Space)).symm
      (pivotalDimension_iso p dual)).trans dy
  refine ⟨δ,S.pivotal_square P.data p,?_⟩
  rw [← P.pairing_norm,pairingNorm_eq ℂ (X := Y) _ _ (p.iso.app Y),
    squaredNorm_pivotal ℂ p Y,dy,dd,pow_two]

variable (R : N.Recoupling ℂ) [RigidCategory R.Space]
local notation "t₀" => S.cross R 0 0

/-- The signed quadratic and irrationality of the vacuum coefficient. -/
theorem vacuum_loop (dual : I → I) (inv : Function.Involutive dual)
    (unique : ∀ a i, N.allows (dual a) a N.unit i = decide (i = N.unitSlot))
    (self : dual Ξ = Ξ)
    (irr : ∀ δ : ℂ, δ ^ 2 = (Fintype.card M : ℂ) * δ + (Fintype.card G : ℂ) →
      ∀ z : ℚ, δ ≠ (z : ℂ)) :
    t₀ ≠ 0 ∧ ∃ ε : ℂ, ε ^ 2 = 1 ∧
      (Fintype.card G : ℂ) * t₀ ^ 2 + ε * (Fintype.card M : ℂ) * t₀ = 1 ∧
      ∀ z : ℚ, ε * t₀ ≠ (z : ℂ) := by
  let P := R.rigidForm dual inv unique
  have ds : P.dual Ξ = Ξ := self
  have tv : t₀ = P.vacuumEntry Ξ := by
    rw [cross,S.zero,Rules.RigidForm.vacuumEntry,ds]
    rfl
  have vac : t₀ ≠ 0 := by rw [tv]; exact (P.invertible Ξ).ne_zero
  obtain ⟨δ,hδ,q⟩ := S.dimension_of_form P ds
  rw [Rules.RigidForm.inverseNorm,ds,← tv] at q
  have w : δ ^ 2 * (t₀ * t₀) = 1 := by rw [← q,inv_mul_cancel₀ (mul_ne_zero vac vac)]
  refine ⟨vac,δ*t₀,?_,?_,?_⟩
  · linear_combination w
  · linear_combination w - t₀^2 * hδ
  · intro z hz
    have hi : δ * (z : ℂ) = 1 := by rw [← hz]; linear_combination w
    apply irr δ hδ z⁻¹
    rw [Rat.cast_inv]
    exact eq_inv_of_mul_eq_one_left hi

end CatLib.FusionMultiplicity.NearGroup
