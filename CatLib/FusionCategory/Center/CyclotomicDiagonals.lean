/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:45:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModularDescent
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.Modular.CongruenceGaloisCoordinates
public import CatLib.NumberTheory.CyclotomicProjection
public import CatLib.NumberTheory.QuadraticCyclotomicCharacter

/-! # The cyclotomic diagonal action of a spherical center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory CongruenceProjection
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "t" => twistScalar ℂ r
local notation "S" => centerNormalizedS p r

include hs ht in
/-- The Galois row permutation and the squared-twist covariance identify
the inverse-diagonal coordinates on any finite congruence action of the
categorical operators. The lifts of the power automorphisms are constructed. -/
theorem centerCyclotomicDiagonals {N : ℕ} [NeZero N]
    (M : CongruenceMatrices (N := N) (fun i => (t i)⁻¹) S)
    (covariance : CenterSquaredTwistSymmetry r := centerSquaredTwistSymmetry p hs r ht) :
    ∃ γ : (ZMod N)ˣ → ℂ ≃+* ℂ,
      (∀ u, γ u (ZMod.stdAddChar (1 : ZMod N))=ZMod.stdAddChar (1 : ZMod N)^(u:ZMod N).val) ∧
      ∀ (u : (ZMod N)ˣ) (b w : L),
        M.action (inversion (ZMod N)) (M.action (diagonal u⁻¹) (basisVector b)) w=γ u (S b w) := by
  let ζ := ZMod.stdAddChar (1 : ZMod N)
  choose σ powσ using fun u : (ZMod N)ˣ => CyclotomicProjection.power_automorphism
    (NeZero.pos N) (ZMod.val_coe_unit_coprime u).symm
  have power (u : (ZMod N)ˣ) : σ u ζ=ζ^(u:ZMod N).val :=
    powσ u _ (stdAddChar_one_primitive N).pow_eq_one
  refine ⟨fun u => (σ u).toRingEquiv,power,?_⟩
  intro u b w
  obtain ⟨π,ε,sign,row,characters⟩ := centerHopf_galois_permutation p hs r ht (σ u).toRingEquiv
  apply M.diagonal_action_of_signed_galois u (σ u).toRingEquiv (stdAddChar_one_primitive N) (power u)
    (fun i j => congrArg (· / _) (sMatrix_swap r i j)) π ε (fun i => sq_eq_one_iff.mpr (sign i)) row
  intro i
  have equal := covariance (σ u).toRingEquiv i (π i) (characters i)
  have field := powσ u _ (M.upper_pow_level i)
  change (σ u).toRingEquiv (σ u (t i)) = t (π i) at equal
  rw [←equal]
  change ((σ u) ((σ u) (t i)))⁻¹ = _
  rw [←map_inv₀,←map_inv₀,field,map_pow,field,←pow_mul,pow_two]

end CatLib.FusionCenter
