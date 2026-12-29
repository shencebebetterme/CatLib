/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:53 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticParameters

/-! # Positions and weights in the quartic dimension field

The automorphisms of the dimension field simultaneously permute the
induction weights, reciprocal codegrees and their ratios. The signed
mass has a minimum at the identity. The ratio has a unique minimum
there, so its four conjugates are distinct.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory IntrinsicSphericalization FusionCenter
  CharacterProjector InducedUnit BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "R" => signedGrothendieckRing C
local notation "f" => signedQuotientCodegree C
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "e" => signedDimensionCharacter C

variable [Fintype (SimpleClass (Cover C))]
variable [Fintype (signedGrothendieckRing C →+* ℂ)]
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois
local notation "L" => dimensionField C
local notation "Γ" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "σ" => dimensionFieldLift C
local notation "J" => characterPerm R
local notation "E" => f (e)
local notation "Y" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
variable {γ : G}

namespace QuarticDeficit
variable (p : QuarticDeficit C γ)

def weight (g : Γ) : ℝ := p.profile.q (J (σ g) (e))
def ratio (g : Γ) : ℝ := p.profile.a (J (σ g) (e))

theorem signed_low : 4 ≤ p.b :=
  p.low.trans (p.product.symm ▸ Nat.le_mul_of_pos_right p.a p.positive)

theorem weight_pos (g : Γ) : 0 < p.weight g := p.profile.qpos _
theorem ratio_pos (g : Γ) : 0 < p.ratio g := p.profile.apos _

theorem weight_eq (g : Γ) :
    (p.weight g : ℂ) = σ g (p.profile.q (e) : ℂ) :=
  (p.profile.qaction _ _).symm

theorem ratio_eq (g : Γ) :
    (p.ratio g : ℂ) = σ g (p.profile.a (e) : ℂ) :=
  (p.profile.aaction _ _).symm

theorem ratio_mem (g : Γ) : (p.ratio g : ℂ) ∈ L := by
  unfold ratio MassProfile.a
  rw [Complex.ofReal_div]
  exact (L).div_mem (p.profile.xmem _) (p.profile.qmem _)

theorem ratio_int (g : Γ) : IsIntegral ℤ (p.ratio g : ℂ) := p.profile.aint _

theorem ratio_formula (g : Γ) :
    (p.ratio g : ℂ) = (σ g (γ E)) / (σ g Y) := by
  rw [p.ratio_eq]
  change σ g ((inductionMass C (e) / conjugateMass C γ (e) : ℝ) : ℂ) = _
  rw [Complex.ofReal_div,conjugateMass_eq,inductionMass_unit,Complex.ofReal_inv,
    inv_div_inv,map_div₀]

theorem ratio_unit : p.ratio 1 = p.profile.a (e) := by
  apply Complex.ofReal_injective
  rw [p.ratio_eq,dimensionFieldLift_one]
  unfold MassProfile.a
  rw [Complex.ofReal_div]
  exact (L).div_mem (p.profile.xmem _) (p.profile.qmem _)

theorem ratio_action (g h : Γ) :
    σ g (p.ratio h : ℂ) = (p.ratio (g*h) : ℂ) := by
  rw [p.ratio_eq h,p.ratio_eq (g*h)]
  exact dimensionFieldLift_mul C g h (p.ratio_unit ▸ p.ratio_mem 1)

theorem weight_action (g h : Γ) :
    σ g (p.weight h : ℂ) = (p.weight (g*h) : ℂ) := by
  rw [p.weight_eq h,p.weight_eq (g*h)]
  exact dimensionFieldLift_mul C g h (p.profile.qmem _)

theorem weight_min (g : Γ) : p.weight 1 ≤ p.weight g := by
  have eq : p.weight 1 = p.profile.q (e) := by
    apply Complex.ofReal_injective
    rw [p.weight_eq]
    exact dimensionFieldLift_one C (p.profile.qmem _)
  rw [eq]
  exact p.profile.qmin (σ g)

theorem ratio_strict (g : Γ) (ne : g ≠ 1) : p.ratio 1 < p.ratio g := by
  rw [p.ratio_unit]
  refine p.strict_ratio (quartic_perfect p.rank p.irrational p.degree) _ ?_
  intro eq
  apply ne
  refine p.signed_lift_injective ?_
  change J (σ g) (e) = J (σ 1) (e)
  rw [eq]
  apply p.profile.x_unique p.profile.unit_mem
  apply Complex.ofReal_injective
  exact (dimensionFieldLift_one C (p.profile.xmem (e))).symm.trans
    (p.profile.xaction _ _)

theorem ratio_injective : Function.Injective p.ratio := by
  intro g h eq
  by_contra ne
  have ht := p.ratio_strict (g⁻¹ * h) (mt inv_mul_eq_one.mp ne)
  have a := congrArg (fun t : ℝ => σ g⁻¹ (t : ℂ)) eq
  simp only [p.ratio_action,inv_mul_cancel,Complex.ofReal_inj] at a
  exact ht.ne a

end QuarticDeficit
end CatLib.RankFive
