/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 10:59:32 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionHom
public import CatLib.TensorCategory.Center.BrauerPicard

/-! # The Brauer–Picard action on the Lagrangian Grassmannian

Nikshych and Riepel (12) transport a central object from the left
to the right. The order of composition in the automorphism group
therefore corresponds to the opposite of the order of the factors
in a relative tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096

namespace MoritaClasses
universe u v
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C]
    [FiniteTensorCategory k C]

/-- Theorem 6.2 in the left-to-right convention of (12). -/
def leftToRight : (MoritaClasses k C C)ᵐᵒᵖ ≃* BraidedAutEquivClass k (Center C) :=
  (MulEquiv.op (brauerPicard k C)).trans (MulEquiv.inv' _).symm

theorem leftToRight_mk (M : MoritaModule k C C) :
    leftToRight k C (MulOpposite.op (ofModule k C M)) = BraidedAutEquivClass.of M.transport :=
  inv_inv _

variable {k C}

/-- A pure product M ⊠ N acts by first applying Φ_M and then Φ_N. -/
theorem leftToRight_product (M N P : MoritaModule k C C)
    (T : BimoduleTensorProduct.{v,max u v} k C C C M.carrier N.carrier P.carrier) :
    leftToRight k C (MulOpposite.op (ofModule k C P)) =
      BraidedAutEquivClass.of N.transport * BraidedAutEquivClass.of M.transport := by
  rw [← mul_of_product M N P T,MulOpposite.op_mul,map_mul,leftToRight_mk,leftToRight_mk]

end MoritaClasses

namespace TwistedGradedVec
open SubgroupDatum ScalarCocycle
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory_center FusionCategory.center
  braidedFusionCenter

variable (𝕜 G : Type) [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Group G] [Fintype G]
local notation "V" => Untwisted 𝕜 G
local notation "Br" => (MoritaClasses 𝕜 (V) (V))ᵐᵒᵖ

/-- Corollary 7.7 for exact Morita bimodule classes. -/
theorem brauerPicard_order :
    Nat.card (Br) =
      Nat.card (ScalarH2 G 𝕜ˣ) * Nat.card (OuterAut G) *
        Nat.card (representationOrbit (𝕜 := 𝕜) G) :=
  (Nat.card_congr (MoritaClasses.leftToRight 𝕜 (V)).toEquiv).trans (centerAut_order G)

/-- Corollary 7.8 for the same classes. -/
def brauerPicardEquiv (noab : ∀ H : Subgroup G, H.Normal → IsMulCommutative H → H = ⊥) :
    (Br) ≃* StabilizerParameters (𝕜 := 𝕜) G :=
  (MoritaClasses.leftToRight 𝕜 (V)).trans (centerAutEquiv noab)

/-- The class corresponding to a pair of automorphism and scalar cocycle
parameters fixes the distinguished copy of Rep(G). -/
def stabilizerBimodule :
    StabilizerParameters (𝕜 := 𝕜) G →* (Br) :=
  (MoritaClasses.leftToRight 𝕜 (V)).symm.toMonoidHom.comp (parameterAction (𝕜 := 𝕜) G)

omit [CharZero 𝕜] in
theorem stabilizerBimodule_injective : Function.Injective (stabilizerBimodule 𝕜 G) :=
  (MoritaClasses.leftToRight 𝕜 (V)).symm.injective.comp parameterAction_injective

theorem mem_stabilizerBimodule_iff (b : Br) :
    b ∈ (stabilizerBimodule 𝕜 G).range ↔
      (show BraidedAutEquivClass 𝕜 (Center (V)) from MoritaClasses.leftToRight 𝕜 (V) b) • (canonicalCopy (𝕜 := 𝕜) G).val =
        (canonicalCopy (𝕜 := 𝕜) G).val := by
  rw [← MulAction.mem_stabilizer_iff,← range_parameterAction]
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,((MoritaClasses.leftToRight 𝕜 (V)).apply_symm_apply _).symm⟩
  · rintro ⟨p,h⟩
    exact ⟨p,(MoritaClasses.leftToRight 𝕜 (V)).symm_apply_eq.mpr h⟩

end TwistedGradedVec
end CatLib
