/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:44:33 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.LineCrossing
public import CatLib.Models.GradedVec.Twist.DoubleCentralizes

/-! # Detecting homogeneous vectors by returns -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory GradedVec SubgroupDatum
open scoped Classical
universe u
variable {k G Γ : Type u} [Field k] [Group G] [Group Γ]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
local notation "T" => Untwisted k Γ
local notation "V" => Untwisted k G
local notation "L" => homogeneousLine _ (trivialTwist k G)
local notation "D" => homogeneousLine _ (trivialTwist k Γ)


open MonoidalLeftAction
open scoped MonoidalLeftAction
variable [Finite G] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction (Untwisted k G) M] [LinearModuleCategory (Untwisted k G) M k]
    {Z : Center (Untwisted k G)} {m : M} [Simple m]

omit [Finite G] [Linear k M] [LinearModuleCategory (Untwisted k G) M k] in
theorem line_simple (m : M) [Simple m] (a : G) : Simple (L a ⊙ₗ m) := by
  let := (isTensorInvertible_of_groupFamily (L) (lineUnitIso _ (trivialTwist k G))
    (GradedVec.lineTensorIso k) a).isEquivalence_actionLeft M
  exact simple_obj (actionLeft M (L a)) m

omit [Finite G] in
theorem detect_line (s : SeparatingReturns Z m) {a : G} {f : L a ⟶ Z.1}
    (zero : ∀ t, CentralReturn Z m t → f ⊵ₗ m ≫ t = 0) : f = 0 := by
  have z : f ⊵ₗ m = 0 := s _ _ _ (fun t ht => (zero t ht).trans Limits.zero_comp.symm)
  by_contra ne
  let : Simple (L a) := GradedVec.simple_line k a
  let := mono_of_nonzero_from_simple ne
  let := line_simple (k := k) m a
  exact Simple.not_isZero (L a ⊙ₗ m)
    (Limits.IsZero.of_mono_eq_zero ((actionRight (V) m).map f) z)

omit [Finite G] in
theorem flux_returns (s : SeparatingReturns Z m) {a : G} (ha : HasFlux Z a) :
    Nonempty (L a ⊙ₗ m ≅ m) := by
  let := line_simple (k := k) m a
  have : Nontrivial (L a ⟶ Z.1) := (fromLineEquiv Z.1 a).nontrivial_congr.mpr ha
  obtain ⟨f,nf⟩ := exists_ne (0 : L a ⟶ Z.1)
  by_contra n
  apply nf
  apply detect_line s
  intro t _
  by_contra e
  let := isIso_of_hom_simple e
  exact n ⟨asIso (f ⊵ₗ m ≫ t)⟩

end CatLib.TwistedGradedVec
