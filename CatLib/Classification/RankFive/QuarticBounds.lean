/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:49:29 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticIndicator
public import CatLib.Classification.RankFive.QuarticSignedIndicator

/-! # Fourier bounds for the quartic descent

Assemble (6.4) in S. Palcoux, *Grothendieck rings of rank 5*, §6.3.
When the exceptional codegree is four the integral indicator determines
the trace and the weighted norm used for the sharper joint bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution
open scoped Classical CatLib.BalancedCover.Cover ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable [Fintype (SimpleClass (Cover C))] [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "L" => dimensionField C
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "e" => signedDimensionCharacter C
local notation "J" => characterPerm (signedGrothendieckRing C)
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "f" => signedQuotientCodegree C
local notation "π" => dimensionGaloisQuotient C
variable {γ : ℂ ≃ₐ[ℚ] ℂ}
open QuarticTrace

namespace SignedDeficit
variable (p : SignedDeficit C γ)
include p

/-- In the cyclic quartic branch, both pair deviations satisfy (6.4).
The quadratic exception determines the square class of every
anti-invariant square root. -/
theorem cycle_bounds (deg : Module.finrank ℚ (dimensionField C) = 4)
    (ψ : K) (out : ψ ∈ p.profile.orbitᶜ) (g : ℕ) (hg : f ψ = g)
    (w : Fin 4 ≃ Γ) (base : w 0 = 1) (q : Fin 4 → ℝ)
    (hq : ∀ i, q i = p.profile.q (J (σ (w i)) (e)))
    (cyc : ∀ i : Fin 4, w i = w 1 ^ i.val) :
    |coeff q 2| ≤ CyclicQuartic.cutoff g ∧
    |q 2 - q 0 + (q 3 - q 1)| ≤ CyclicQuartic.cutoff g ∧
    (q 2 - q 0)^2 + (q 3 - q 1)^2 ≤ 1/4 ∧
    ((coeff q 2)^2 ≤ 1/3 ∨
      ∀ (W : ℂ) (u : ℕ), W ∈ L → σ (w 1) W = -W → W^2 = u → IsSquare (2*u)) := by
  let := Fintype.ofFinite (Γ)
  let := fusionCategory_center ℂ (Cover C)
  let : Finite (SimpleClass (Center (Cover C))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover C)))
  apply p.cyclic_indicator_bounds hq base cyc (p.weight_sum hq deg out hg)
  intro four η c even
  have hψ : f ψ = 4 := by rw [hg,four]; norm_num
  exact p.translate_indicator hq η (signedIndicatorWeight C) c
    (p.signed_indicator_trace_four deg ψ out hψ).2
    (p.signed_indicator_norm_four deg ψ out hψ).le
    (signed_joint_even C (π) (dimensionGaloisQuotient_apply C) η even)

end SignedDeficit
end CatLib.RankFive
