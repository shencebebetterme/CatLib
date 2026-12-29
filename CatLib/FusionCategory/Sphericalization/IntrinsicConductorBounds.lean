/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:47:15 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.BalancedCentralSign
public import CatLib.FusionCategory.Sphericalization.SignedGaloisField
public import CatLib.FusionCategory.Center.SignedConductorBounds
public import CatLib.FusionCategory.Center.CongruenceTheorem

/-! # Conductor obstructions for the two integral quotients of sphericalization -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization

open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit BalancedCover
  CentralInvolution CongruenceProjection IntermediateField
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Cover C))] [IsFusionCategory ℂ (Center (Cover C))]
    [Fintype (SimpleClass (Center (Cover C)))]
local notation "p" => coverPivotal C
local notation "r" => ribbonCenterOfSpherical ℂ p (coverPivotal_spherical C)
local notation "N" => ribbonTwistLevel r
local notation "K" => dimensionField C

/-- Both conductor inequalities for characters of the ordinary Grothendieck
ring and its signed counterpart. The orbit and its weight are specified on
the dimension field. Central congruence constructs the finite representation
at its actual twist level. -/
theorem quotient_conductor_bounds
    {G O I : Type*} [Fintype G] [Fintype O] [Fintype I]
    (σ : G → ℂ ≃+* ℂ)
    (distinct : Function.Injective (fun g => (σ g).toRatAlgEquiv.toAlgHom.comp (K).val))
    (χ : O → GrothendieckRing C →+* ℂ) (ordinary : Function.Injective χ)
    (ψ : I → signedGrothendieckRing C →+* ℂ) (signed : Function.Injective ψ)
    (ξ : DirichletCharacter ℂ N) (η : G → ℂ) (unit : ∀ g, ‖η g‖=1)
    (orbit : ∀ (u : (ZMod N)ˣ) (τ : ℂ ≃+* ℂ),
      τ (ZMod.stdAddChar (1 : ZMod N)) = ZMod.stdAddChar (1 : ZMod N)^(u:ZMod N).val →
      ∃ π : Equiv.Perm G, (∀ g, η g = ξ u * η (π g)) ∧
        ∀ (g : G) (x : K), τ (σ g x) = σ (π g) x) :
    let W (x : ℂ) := ‖∑ g, η g * (σ g x)⁻¹‖^2
    let plus := ∑ o, W (dualCodegree (χ o))
    let minus := ∑ i, W (signedQuotientCodegree C (ψ i))
    minus + 2*plus ≤ 4*Fintype.card G / ξ.conductor ∧
      minus ≤ Fintype.card G * ((ξ.conductor.gcd 4 : ℝ) / ξ.conductor) ∧
      plus ≤ Fintype.card G * ((ξ.conductor.gcd 4 : ℝ) / ξ.conductor) := by
  let M := centerCongruenceMatrices p (coverPivotal_spherical C) r (centerBraidingTwist_induced p)
  obtain ⟨γ,power,diagonal⟩ := centerCyclotomicDiagonals p (coverPivotal_spherical C) r
    (centerBraidingTwist_induced p) M
  let F := forgetGrothendieckRing C
  let q := quotientMap (signClass C + 1)
  let X : O ⊕ I → GrothendieckRing (Cover C) →+* ℂ :=
    Sum.elim (fun o => (χ o).comp F) (fun i => (ψ i).comp q)
  have positive (o : O) : X (.inl o) (signClass C) = 1 := by
    change χ o (forgetGrothendieckRing C (GrothendieckRing.of (signObject C))) = 1
    rw [forgetGrothendieckRing_of,show (signObject C).obj = 𝟙_ C from rfl,GrothendieckRing.of_unit,map_one]
  have negative (i : I) : X (.inr i) (signClass C) = -1 := by
    change ψ i (quotientMap (signClass C + 1) (signClass C)) = -1
    rw [quotientMap_add_one,map_neg,map_one]
  have inj : Function.Injective X := by
    rintro (a|a) (b|b) h
    · apply congrArg Sum.inl
      exact ordinary (RingHom.ext fun y => by
        obtain ⟨x,rfl⟩ := forgetGrothendieckRing_surjective C y
        exact DFunLike.congr_fun h x)
    · have clash := (positive a).symm.trans ((DFunLike.congr_fun h (signClass C)).trans (negative b))
      norm_num at clash
    · have clash := (negative a).symm.trans ((DFunLike.congr_fun h (signClass C)).trans (positive b))
      norm_num at clash
    · apply congrArg Sum.inr
      exact signed (RingHom.ext fun y => by
        obtain ⟨x,rfl⟩ := RingCon.mk'_surjective (TwoSidedIdeal.span ({signClass C+1} : Set _)).ringCon y
        exact DFunLike.congr_fun h x)
  have sep : Function.Injective (fun g => (σ g).toRingHom.comp (pivotalCharacter p)) := by
    intro a b h
    apply distinct
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨i,rfl⟩
    have val := DFunLike.congr_fun h (GrothendieckRing.of (BalancedCover.positive C i))
    have d : pivotalDimension ℂ p (BalancedCover.positive C i) = simpleDimension C i :=
      coverPivotal_dimension C _
    change σ a (simpleDimension C i) = σ b (simpleDimension C i)
    simpa [pivotalCharacter_of,d] using val
  have estimates := NegativeCentralInvolution.ordinary_signed_conductor_bounds
    (coverPivotal_spherical C) (negativeCentralInvolution C) M γ diagonal σ sep X inj
    positive negative ξ η unit (fun u => by
      obtain ⟨π,weights,equiv⟩ := orbit u (γ u) (power u)
      refine ⟨π,weights,fun g W => equiv g ⟨_,(K).div_mem (coverDimension_mem_dimensionField W.rep.1) ?_⟩⟩
      exact (K).sum_mem fun i _ => (K).toSubalgebra.pow_mem (coverDimension_mem_dimensionField i.rep) 2)
  simpa only [X,F,q,Sum.elim_inl,Sum.elim_inr,ordinaryCodegree_pullback,signedQuotientCodegree_pullback,
    mul_div_cancel_left₀ _ (two_ne_zero : (2:ℂ) ≠ 0)] using estimates

end CatLib.IntrinsicSphericalization
