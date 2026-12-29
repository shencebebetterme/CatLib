/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:02:00 +08:00
-/
module

public import CatLib.Classification.RankFive.Characters
public import CatLib.FusionCategory.Center.OddCodegreeIndicator

/-! # Frobenius–Schur rows with odd formal codegree in rank five -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory CharacterProjector FusionCenter
open scoped Classical
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (rank : Fintype.card (SimpleClass C) = 5) (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "R" => (GrothendieckRing C →+* ℂ)
local notation "L" => SimpleClass (Center C)

include rank hs

theorem odd_codegree_indicator_of_mul (χ : R) {z : ℂ} {f : ℕ}
    (iz : IsIntegral ℤ z) (hf : dualCodegree χ * z = f) (odd : Odd f) :
    ∃ σ : ℂ ≃ₐ[ℚ] ℂ, (∑ i : SimpleClass C, secondIndicator p i.rep *
      χ (GrothendieckRing.of i.rep)) / dualCodegree χ = (σ (dualCodegree χ))⁻¹ := by
  obtain ⟨σ,h⟩ := odd_character_indicators p hs (rowEquiv rank)
  exact ⟨σ,h χ iz hf odd⟩

theorem odd_codegree_indicator (χ : R) {f : ℕ} (hf : dualCodegree χ = f) (odd : Odd f) :
    ∑ i : SimpleClass C, secondIndicator p i.rep * χ (GrothendieckRing.of i.rep) = 1 :=
  odd_character_indicator p hs (rowEquiv rank) χ hf odd

variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

theorem odd_codegree_twist_two (r : RibbonStructure (Center C))
    (ht : CenterTwistInducedBy p r.toBraidingTwist)
    (χ : R) {f : ℕ} (hf : dualCodegree χ = f) (odd : Odd f)
    (rat : ∀ i : SimpleClass C, ∃ z : ℤ, χ (GrothendieckRing.of i.rep) = z)
    (A : L) (ha : twistScalar ℂ r A = 1)
    (row : ∀ W : L, centerNormalizedS p r A W =
      χ (GrothendieckRing.of W.rep.1) / dualCodegree χ)
    (j : L) (hj : twistScalar ℂ r j = 1) :
    let S := centerNormalizedS p r
    ∑ i : L, S j i * twistScalar ℂ r i ^ 2 * S i A = S j A := by
  intro S
  obtain ⟨σ,h⟩ := odd_character_moments p hs r ht (rowEquiv rank)
  have fixed (X : C) : σ (χ (GrothendieckRing.of X)) = χ (GrothendieckRing.of X) := by
    rw [GrothendieckRing.of_eq_sum_simples ℂ X,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨z,hz⟩ := rat i
    rw [map_zsmul,hz,map_zsmul,map_intCast]
  rw [h χ isIntegral_one ((mul_one _).trans hf) odd A ha row j hj,
    show S j A = S A j from congrArg (· / _) (sMatrix_swap r j A),row,hf,map_div₀,
    fixed,map_natCast]
  exact ((row j).trans (by rw [hf])).symm

end CatLib.RankFive
