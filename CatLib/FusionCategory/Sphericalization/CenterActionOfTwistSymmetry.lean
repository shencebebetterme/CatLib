module

public import CatLib.FusionCategory.Sphericalization.CenterCyclotomicAction
public import CatLib.FusionCategory.Center.RibbonGaloisSymmetry
public import CatLib.FusionCategory.Center.ModularDescent
public import CatLib.Modular.CongruenceGaloisCoordinates
public import CatLib.NumberTheory.CyclotomicProjection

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
  let ζ := ZMod.stdAddChar (1 : ZMod N)
  choose σ powσ using fun u : (ZMod N)ˣ => CyclotomicProjection.power_automorphism
    (NeZero.pos N) (ZMod.val_coe_unit_coprime u).symm
  have power (u : (ZMod N)ˣ) : σ u ζ=ζ^(u:ZMod N).val :=
    powσ u _ (stdAddChar_one_primitive N).pow_eq_one
  refine { matrices := M, conjugation := fun u => (σ u).toRingEquiv, power := power, diagonal_action := ?_ }
  intro u b w
  obtain ⟨π,ε,sign,row,characters⟩ := centerHopf_galois_permutation p (coverPivotal_spherical sd) r
    (centerBraidingTwist_induced p) (σ u).toRingEquiv
  apply M.diagonal_action_of_signed_galois u (σ u).toRingEquiv (stdAddChar_one_primitive N) (power u)
    (fun i j => congrArg (· / _) (sMatrix_swap r i j)) π ε (fun i => sq_eq_one_iff.mpr (sign i)) row
  intro i
  have equal := covariance (σ u).toRingEquiv i (π i) (characters i)
  have field := powσ u _ (M.upper_pow_level i)
  change (σ u).toRingEquiv (σ u (t i)) = t (π i) at equal
  rw [←equal]
  change ((σ u) ((σ u) (t i)))⁻¹ = _
  rw [←map_inv₀,←map_inv₀,field,map_pow,field,←pow_mul,pow_two]

/-- At the twist level, the two categorical statements on the canonical
integral representation give the action used in the conductor argument. -/
def CenterCyclotomicAction.ofCongruenceKernel [NeZero (ribbonTwistLevel r)]
    (kernel : CenterCongruenceKernel p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p))
    (covariance : CenterSquaredTwistSymmetry r) : CenterCyclotomicAction sd (ribbonTwistLevel r) :=
  CenterCyclotomicAction.ofTwistSymmetry sd
    (centerCongruenceMatricesOfKernel p (coverPivotal_spherical sd) r (centerBraidingTwist_induced p) kernel)
    covariance

end CatLib.SelfDualSphericalization
