/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:48:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiberDual.Hopf
public import CatLib.HopfAlgebra.FiniteModuleRep.Cofree
public import CatLib.TensorCategory.Module.InternalEnd

/-! # The algebra of the line in the forgetful module over Rep(H) -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep.Standard
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u

open ModuleInternalHom FiniteFiberFunctor WithConv
open scoped TensorProduct RingTheory.LinearMap
attribute [local instance] tensor
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "P" => fiber k H
local notation "L" => Vec.line (P)
local notation "U₀" => cofree k H

def functional (X : FiniteModuleRep k H) :
    Module.Dual k X.V ≃ (X ⊙ₗ (L) ⟶ (L)) where
  toFun p := ObjectProperty.homMk (ModuleCat.ofHom (p.comp (TensorProduct.rid k X.V).toLinearMap))
  invFun u := u.hom.hom.comp (TensorProduct.rid k X.V).symm.toLinearMap
  left_inv p := by
    apply LinearMap.ext
    intro x
    exact congrArg p ((TensorProduct.rid k X.V).apply_symm_apply x)
  right_inv u := by
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg u.hom.hom ((TensorProduct.rid k X.V).symm_apply_apply x)

/-- The cofree object represents the end of the line. -/
def cofreeLine : ModuleInternalHom (FiniteModuleRep k H) (L) (L) (U₀) where
  homEquiv {X} := (cofreeEquiv k H X).trans (functional k H X)
  homEquiv_comp := by
    intro X Y f g
    change functional k H X (cofreeEquiv k H X (f ≫ g)) =
      f ⊵ₗ (L) ≫ functional k H Y (cofreeEquiv k H Y g)
    apply ObjectProperty.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x r
    change cofreeCounit k H (g.hom.hom (f.hom.hom ((show k from r) • x))) =
      cofreeCounit k H (g.hom.hom ((show k from r) • f.hom.hom x))
    rw [map_smul]

def convolution : Mon (FiniteModuleRep k H) := endAlgebra (cofreeLine k H)

local notation "mult" => composition (cofreeLine k H) (cofreeLine k H) (cofreeLine k H)
theorem convolution_at_one (p q : Module.Dual k H) :
    cofreeCounit k H ((mult).hom.hom (p ⊗ₜ[k] q)) = p 1 * q 1 := by
  have e := composition_eval (cofreeLine k H) (cofreeLine k H) (cofreeLine k H)
  have w := congrArg (fun u : ((U₀) ⊗ (U₀)) ⊙ₗ (L) ⟶ (L) =>
    u.hom.hom ((p ⊗ₜ[k] q) ⊗ₜ[k] (1:k))) e
  change cofreeCounit k H ((1:k) • (mult).hom.hom (p ⊗ₜ[k] q)) =
    cofreeCounit k H (cofreeCounit k H ((1:k) • q) • p) at w
  rw [one_smul,one_smul,map_smul,smul_eq_mul,mul_comm] at w
  exact w

/-- Multiplication is convolution in the given order. -/
theorem convolution_mul (p q : Module.Dual k H) :
    (show Module.Dual k H from (mult).hom.hom (p ⊗ₜ[k] q)) =
      (toConv p * toConv q).ofConv := by
  apply LinearMap.ext
  intro a
  have ev (r : (U₀).V) : (show Module.Dual k H from r) a =
      cofreeCounit k H ((U₀).ρ a r) := by
    change _ = (show Module.Dual k H from r) (1*a)
    rw [one_mul]
  rw [ev,← (mult).comm,← QuantumDouble.pair_comul]
  change cofreeCounit k H ((mult).hom.hom ((FiniteModuleRep.tensor (U₀) (U₀)).ρ a (p ⊗ₜ[k] q))) = _
  rw [tensor_ρ_apply_tmul]
  generalize Coalgebra.comul (R:=k) a = t
  induction t with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul a b =>
    rw [TensorProduct.map_tmul,FiniteDual.pair_tmul,convolution_at_one]
    change p (1*a) * q (1*b) = p a * q b
    rw [one_mul,one_mul]

/-- The unit is the counit of H. -/
theorem convolution_one :
    (show Module.Dual k H from (identity (cofreeLine k H)).hom.hom (1:k)) =
      Coalgebra.counit (R:=k) := by
  let u := identity (cofreeLine k H)
  have e := identity_eval (cofreeLine k H)
  have v := congrArg (fun t : 𝟙_ (FiniteModuleRep k H) ⊙ₗ (L) ⟶ (L) =>
    t.hom.hom ((1:k) ⊗ₜ[k] (1:k))) e
  change cofreeCounit k H ((1:k) • u.hom.hom (1:k)) = (1:k) • (1:k) at v
  rw [one_smul,one_smul] at v
  apply LinearMap.ext
  intro a
  have w := congrArg (cofreeCounit k H) (u.comm a (1:k))
  change cofreeCounit k H (u.hom.hom (Coalgebra.counit (R:=k) a • (1:k))) =
    (show Module.Dual k H from u.hom.hom (1:k)) (1*a) at w
  rw [map_smul,map_smul,v,smul_eq_mul,mul_one,one_mul] at w
  exact w.symm

end CatLib.FiniteModuleRep.Standard
