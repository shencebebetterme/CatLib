/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:50:49 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PerronQuadratic
public import CatLib.Classification.RankFive.QuarticSignedIndicator

/-! # Joint Fourier estimates on the positive and signed quotients -/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter
  CatLib.IntrinsicSphericalization CatLib.BalancedCover
open scoped Classical CatLib.BalancedCover.Cover

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "K" => dimensionField C
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)

section
variable (p : PivotalStructure C) (hs : p.IsSpherical)
    (hp : ∀ i : SimpleClass C, pivotalDimension ℂ p i.rep = (fusionFPDim ℂ i.rep : ℂ))
local notation "x" => perronReciprocal C
local notation "y" => indicatorPerron p hs hp
example (deg : Module.finrank ℚ K = 2) (τ : G) (ne : τ ≠ 1) :
    let Δ := (τ x:ℂ).re - (x:ℂ).re
    let Γ := (τ y:ℂ).re - (y:ℂ).re
    |4*Δ + Γ| ≤ 3 / Real.sqrt 5 ∨ Δ^2 ≤ 1/8 := by
  obtain ⟨c, h | h, gap, _, _, sharp⟩ := perron_quadratic p hs hp deg τ ne
  · exact Or.inl (sharp h)
  · exact Or.inr (gap.trans (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)))

variable [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
example (deg : Module.finrank ℚ K = 3) (rank : Fintype.card (SimpleClass C) = 5) :
    2 * |(∑ g : G, (g x:ℂ).re) - 3/5| + 1/5 ≤ ∑ g : G, (g y:ℂ).re := by
  have h := (perron_trace_bounds p hs hp).2
  rw [deg,rank] at h
  norm_num at h
  linarith
end

section
variable [Fintype (SimpleClass (Cover C))]
  [Fintype (dimensionField C ≃ₐ[ℚ] dimensionField C)]
local notation "q" => signedReciprocal C
local notation "y" => signedIndicatorWeight C

example {N : ℕ} [NeZero N] (π : (ZMod N)ˣ →* G)
    (hπ : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃ₐ[ℚ] ℂ),
      τ (ZMod.stdAddChar (1:ZMod N)) = ZMod.stdAddChar (1:ZMod N)^(u:ZMod N).val →
        ∀ x : K, (π u x : ℂ) = τ x) (η : G →* ℂˣ) :
    let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom (η.comp π)
    Even χ.conductor →
      ‖∑ g : G, (η g:ℂ) * (g (q+y):ℂ)‖ ≤ 2 / Real.sqrt χ.conductor :=
  signed_joint_even C π hπ η

example [Fintype (signedGrothendieckRing C →+* ℂ)] {γ : ℂ ≃ₐ[ℚ] ℂ}
    (p : RankFive.SignedDeficit C γ) (deg : Module.finrank ℚ K = 4)
    (ψ : signedGrothendieckRing C →+* ℂ) (out : ψ ∈ p.profile.orbitᶜ)
    (hp : signedQuotientCodegree C ψ = 4) :
    (∑ g : G, (g y:ℂ).re) = 1 ∧
      (∑ g : G, (g y:ℂ).re ^ 2 / (g q:ℂ).re) = 5 :=
  ⟨(p.signed_indicator_trace_four deg ψ out hp).2,
    p.signed_indicator_norm_four deg ψ out hp⟩

end
