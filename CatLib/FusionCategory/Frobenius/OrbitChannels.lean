/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 01:41:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ChannelGalois
public import CatLib.FusionCategory.Frobenius.PrimeChannel
public import CatLib.FusionCategory.Frobenius.PairedGram
public import CatLib.FusionCategory.Sphericalization.Rules

/-! # Central restrictions on the diagonal of an adjoint action

For a self-dual generator, the multiplicities from the square are
the central restriction matrix applied to the loop counts at that
generator. This gives field, parity and prime tests for the remaining
two spectral cases in the degree-two reduction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
variable [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "J" => SimpleClass (Center C)
local notation "B" => restrictionCoeff ℂ (Center.forget C)
local notation "R" => ribbonCenterOfSpherical ℂ p hs
local notation "t" => twistScalar ℂ (R)
local notation "D" => (∑ i : I, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2)

omit [Fintype J] in
def loopCount (x : I) (b : J) : ℕ :=
  ∑ a : I, fusionMultiplicity ℂ a.rep x.rep x.rep * B a b

omit [Fintype J] [IsFusionCategory ℂ (Center C)] in
theorem loopCount_eq (x : I) (sd : x.rep ≅ x.repᘁ) (b : J) :
    loopCount x b = Module.finrank ℂ (b.rep.1 ⟶ x.rep ⊗ x.rep) := by
  refine Eq.trans ?_ (hom_finrank_image ℂ (𝟭 C) b.rep.1 (x.rep ⊗ x.rep)).symm
  apply sum_congr rfl
  intro a _
  exact congrArg₂ (· * ·) (SelfDualSphericalization.fusionMultiplicity_swap_outer a.rep x.rep x.rep sd)
    (simple_hom_finrank_swap ℂ a.rep b.rep.1)

theorem loop_twist_field (x : I) (sd : x.rep ≅ x.repᘁ)
    (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K]
    (ratios : ∀ z ∈ spectrum p hs x, ∀ w ∈ spectrum p hs x, z^2 / w^2 ∈ K)
    (b : J) (odd : ¬ Even (loopCount x b)) : t b ∈ K :=
  channel_twist_field p hs x sd K ratios b (by rwa [← loopCount_eq x sd b])

/-- Necessary conditions on the four-twist branch. -/
structure FourthChannels (x : I) : Prop where
  even : ∀ b : J, t b ≠ 1 → Even (loopCount x b)
  effective : ∀ m : ℕ, m.Prime → Odd m → ∀ b : J, ∃ k : ℕ,
    Module.finrank ℂ (b.rep.1 ⟶ tensorPowerObject x.rep m) = B x b + m*k

theorem fourth_channels (x : I) (sd : x.rep ≅ x.repᘁ)
    (roots : ∀ z ∈ spectrum p hs x, z^4 = 1) : FourthChannels p hs x := by
  refine ⟨fun b h => ?_,fun _ => fourth_prime_channels p hs x sd roots⟩
  rw [loopCount_eq x sd b]
  exact square_channel p hs x sd roots b h

theorem FourthChannels.prime {x : I} (h : FourthChannels p hs x) (m : ℕ)
    (prime : m.Prime) (odd : Odd m) : PowerGram x m :=
  power_gram_of_channels x m (h.effective m prime odd)

theorem channel_alternatives (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (sd : x.rep ≅ x.repᘁ) (gen : IsTensorGenerator x.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    {V : Set I} (center : CenterObstruction p hs V) (out : x ∉ V)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    ((∀ z ∈ spectrum p hs x, z^4 = 1) ∧ IsIntegralFusion (C := C) ℂ ∧ FourthChannels p hs x) ∨
      (6 ≤ (spectrum p hs x).card ∧ PairedGram x V 6) := by
  have lo := (center.twists x out).2 ⟨sd⟩
  obtain ⟨k,hk⟩ := even_spectrum p hs x gen two
  by_cases h : (spectrum p hs x).card = 4
  · have missing : ¬ IsIntegral ℤ (D / pivotalDimension ℂ p x.rep) := by
      intro h
      apply fail
      rw [intrinsic_eq_spherical _ _ hs,squaredNorm_eq_pivotal_sq _ hs,← div_pow]
      exact h.pow 2
    obtain ⟨int,roots⟩ := integral_four_of_no_cubic p hs x sd gen (no_cubic_of_order_two x sd gen two) h missing
    exact Or.inl ⟨roots,int,fourth_channels p hs x sd roots⟩
  have six : 6 ≤ (spectrum p hs x).card := by omega
  exact Or.inr ⟨six,center.paired two x (generator_nontrivial x gen two) six⟩

theorem channels_of_failure (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (sd : x.rep ≅ x.repᘁ) (gen : IsTensorGenerator x.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (fail : ¬ IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :
    (IsIntegralFusion (C := C) ℂ ∧ FourthChannels p hs x) ∨
      (6 ≤ (spectrum p hs x).card ∧ PairedGram x (bad C x) 6) := by
  rcases channel_alternatives p hs s x sd gen two (center_obstruction_of_failure p hs s x fail)
    (obstruction_of_failure s x 0 fail).outside fail with ⟨_,h⟩ | h
  · exact .inl h
  exact .inr h

include hs in
theorem of_power_gram (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (x : I) (sd : x.rep ≅ x.repᘁ) (gen : IsTensorGenerator x.rep)
    (two : Nat.card (fusionUniversalGradingGroup ℂ C) = 2)
    (small : ¬ PairedGram x (bad C x) 6)
    {m : ℕ} (prime : m.Prime) (odd : Odd m) (test : ¬ PowerGram x m) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  rcases channels_of_failure p hs s x sd gen two fail with ⟨_,h⟩ | ⟨_,h⟩
  · exact test (h.prime p hs m prime odd)
  exact small h

end CatLib.Frobenius.Tower
