/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:56:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RibbonChannelActions

/-! # Regular splitting of the two-channel algebra at every label -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Tree
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Cable
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {P : N.RigidForm ℂ}

attribute [local instance] simple_line
open FusionCenter
variable [BraidedCategory P.Space] (r : RibbonStructure P.Space) (s : System P.Space κ)

theorem order (a b c d : I) (g : FreePair) (n : ℕ)
    (h : s.op (P.line a) (P.line b) (P.line c) (g^n) = 1) :
    action s a b c d g ^ n = 1 := by
  let k := s.op (P.line a) (P.line b) (P.line c)
  have z : k (g^n)⁻¹ = 1 := by
    have e := map_mul k (g^n)⁻¹ (g^n)
    rw [inv_mul_cancel,map_one,show k (g^n) = 1 from h,mul_one] at e
    exact e.symm
  rw [← map_pow]
  change padded P a b c d (k (g^n)⁻¹) = 1
  rw [z,padded_one]

theorem atPlace [Fintype (SimpleClass P.Space)] :
    AtPlace κ (ribbonTwistLevel r) (action s) where
  cont a b c d := action_continuous a b c d s
  fst a b c d := order s a b c d _ _ (first_period r s _ _ _)
  snd a b c d := order s a b c d _ _ (second_period r s _ _ _)

include r in
/-- The place and the gauge are shared by all triples. The colors and
the intermediate multiplicities can be arbitrary. -/
theorem regular (w : WeightedPentagons) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ)
      (s : System P.Space κ), RegularSplitting (action s) := by
  let := SimpleClass.fintype ℂ P.Space
  obtain ⟨U,d⟩ := dominating P.Space
  obtain ⟨p,h,i,⟨m⟩,⟨t⟩⟩ := Four.simultaneous U d
  exact ⟨p,h,i,m,w.regular (atPlace r m) (ribbonTwistLevel_pos r)
    (channel_form r m) (realizes m t d)⟩

end Tree


end CatLib.Frobenius.Growth
