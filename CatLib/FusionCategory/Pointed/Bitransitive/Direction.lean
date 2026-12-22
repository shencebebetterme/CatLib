/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 10:51:43 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Bitransitive.Image
public import CatLib.FusionCategory.Pointed.Bitransitive.Klein

/-! # Direction of equation (33) in Nikshych–Riepel -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.TwoFactors.Klein
open CategoryTheory MonoidalCategory FusionCenter SubgroupDatum BraidedAutEquivClass
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 4500
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
local notation "V" => Untwisted k K
local notation "h₀" => trivialTwist k K
local notation "S₀" => Subtype.val (canonicalCopy (𝕜 := k) K)
local notation "Triples" => DoubleTriple (fun _ _ _ : K => (1 : kˣ))

/-- The printed support in (33) is impossible, irrespective of the
bicharacter. The preimage has precisely that support. -/
theorem counterexample :
    let Φ : BraidedAutEquivClass k (Center (V)) := of (model (data k) (admissible k)).transport
    ∃ Q : Triples, Q.Alternating ∧
      (∀ a, a ∈ Q.K ↔ left K a ∈ (data k).H) ∧
      Φ • (show ClosedSimpleClasses k (Center (V)) from Q.subcategory (h₀)) = S₀ ∧
      ∀ R : Triples, (∀ a, a ∈ R.K ↔ left K a ∈ (data k).H) →
        Φ • S₀ ≠ R.subcategory (h₀) := by
  intro Φ
  obtain ⟨Q,hq,eq,labels,_⟩ := preimage (data k) (admissible k)
  refine ⟨Q,hq,labels,eq,fun R h e => ?_⟩
  exact (different k).2 (image_bound (data k) (admissible k) R e _ ((h _).mpr (different k).1))

end CatLib.TwistedGradedVec.TwoFactors.Klein
