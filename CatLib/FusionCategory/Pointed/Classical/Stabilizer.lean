/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:39:39 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.KleinOrbit

/-! # The canonical stabilizer when a commuting pair detects the multiplier -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.Grassmannian
open CategoryTheory FusionCenter DoubleTriple SubgroupDatum ScalarCocycle
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400
variable {G k : Type} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
local notation "A" => BraidedAutEquivClass k (Center (Untwisted k G))
local notation "S₀" => canonicalCopy (𝕜 := k) G
local notation "h₀" => trivialTwist k G
local notation "w" => (fun _ _ _ : G => (1 : kˣ))
local notation "O" => representationOrbit (𝕜 := k) G
local notation "S" => MulAction.stabilizer (BraidedAutEquivClass k (Center (Untwisted k G))) (Subtype.val (canonicalCopy (𝕜 := k) G))

variable (k G) in
theorem stabilizer_eq :
    MulAction.stabilizer (A) (show O from S₀) = S := by
  ext a
  exact ⟨fun e => congrArg Subtype.val (show a • (show O from S₀) = _ from e),
    fun e => Subtype.ext e⟩

variable {a b : G} (d : Detects k a b)
include d

theorem stab_card :
    Nat.card (MulAction.stabilizer (A) (show O from S₀)) = 2 * Nat.card (OuterAut G) := by
  rw [stabilizer_eq,← Nat.card_congr (stabilizerEquiv (𝕜 := k) G).toEquiv,
    Nat.card_congr (SemidirectProduct.equivProd (φ := outerAction G kˣ)),Nat.card_prod,d.card]

theorem stab_exponent (h : Nat.card (OuterAut G) = 2)
    (u : MulAction.stabilizer (A) (show O from S₀)) : u^2=1 := by
  suffices t : ∀ v : S, v^2=1 by
    revert u
    rw [stabilizer_eq]
    exact t
  intro v
  obtain ⟨x,rfl⟩ := (stabilizerEquiv (𝕜 := k) G).surjective v
  rw [← map_pow]
  refine (congrArg (stabilizerEquiv (𝕜 := k) G) ?_).trans (map_one _)
  have f : outerAction G kˣ x.right x.left = x.left := by
    by_cases ne : x.left = 1
    · rw [ne,map_one]
    exact d.eq_of_ne _ _ (fun e => ne ((map_eq_one_iff _
      (outerAction G kˣ x.right).injective).mp e)) ne
  have l : x.left^2 = 1 := by simpa only [d.card] using (pow_card_eq_one' (x := x.left))
  have r : x.right^2 = 1 := by simpa only [h] using (pow_card_eq_one' (x := x.right))
  rw [pow_two,SemidirectProduct.mul_def,f,← pow_two,← pow_two,l,r]
  rfl

end CatLib.TwistedGradedVec.Grassmannian