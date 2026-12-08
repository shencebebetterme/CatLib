module

public import CatLib.FusionCategory.Sphericalization.CenterCyclotomicAction
public import CatLib.FusionCategory.Center.CyclotomicDiagonals

/-! # Constructing the cyclotomic action from squared-twist covariance -/

@[expose] public section
noncomputable section
namespace CatLib.SelfDualSphericalization
open CategoryTheory MonoidalCategory FusionCenter CongruenceProjection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] monoidal abelian coverRigid coverMonoidalPreadditive coverFusion centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] (sd : SelfDualSimples C)
    [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
    [Fintype (SimpleClass (Center (Cover sd)))]
local notation "L" => SimpleClass (Center (Cover sd))
local notation "p" => coverPivotal sd
local notation "r" => ribbonCenterOfSpherical ℂ p (coverPivotal_spherical sd)
local notation "t" => twistScalar ℂ r
local notation "S" => centerNormalizedS p r

/-- The categorical squared-twist covariance is Dong–Lin–Ng, equation (4.6).
Once the center action factors at level `N`, it determines the diagonal
action needed by both conductor estimates. -/
def CenterCyclotomicAction.ofTwistSymmetry {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N := N) (fun i => (t i)⁻¹) S)
    (covariance : ∀ (σ : ℂ ≃+* ℂ) (i j : L),
      σ.toRingHom.comp (hopfLinkCharacter r i) = hopfLinkCharacter r j →
      σ (σ (t i)) = t j) : CenterCyclotomicAction sd N := by
  let h := centerCyclotomicDiagonals p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p) M covariance
  exact { matrices := M, conjugation := h.choose, power := h.choose_spec.1, diagonal_action := h.choose_spec.2 }

/-- At the twist level, the two categorical statements on the canonical
integral representation give the action used in the conductor argument. -/
def CenterCyclotomicAction.ofCongruenceKernel [NeZero (ribbonTwistLevel r)]
    (kernel : CenterCongruenceKernel p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p))
    (covariance : CenterSquaredTwistSymmetry r) : CenterCyclotomicAction sd (ribbonTwistLevel r) :=
  CenterCyclotomicAction.ofTwistSymmetry sd
    (centerCongruenceMatricesOfKernel p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p) kernel)
    covariance

end CatLib.SelfDualSphericalization
