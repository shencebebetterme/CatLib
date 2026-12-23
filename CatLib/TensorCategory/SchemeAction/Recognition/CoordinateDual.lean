/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:54:52 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.CoordinateAlgebra

/-! # The cofree action at the unit reads the original coproduct and counit -/

@[expose] public section
noncomputable section
namespace CatLib.SchemeAction.Recognition
open CategoryTheory MonoidalCategory Category Limits
open scoped TensorProduct Bimonad
open FiniteModuleRep Family
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "A" => cofree k H
local notation "c" => cofreeCounit k H
open MonoidalLeftAction Bimonad.Cross Functor.OplaxMonoidal
open scoped MonoidalLeftAction
attribute [local instance] algebra Abelian.hasFiniteBiproducts
variable {C D : Type (u+1)} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D] [MonoidalLeftAction (FiniteModuleRep k H) D]
  {F : C ⥤ D} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] {L : D ⥤ C}
local notation "M" => leftActionMonad D (cofree k H)
open TensorExactSequence
namespace Tests
variable (d : Tests k H D)

variable (k H) in
def dualPair : H ⊗[k] H →ₗ[k] Module.Dual k ((A) ⊗ (A)).V :=
  (TensorProduct.dualDistribEquiv k (A).V (A).V).toLinearMap ∘ₗ
    TensorProduct.map (Module.evalEquiv k H).toLinearMap (Module.evalEquiv k H).toLinearMap

theorem pair_comul (h : H) : dualPair k H (Coalgebra.comul (R := k) h) =
    (Module.evalEquiv k H h).comp (mult k H).hom.hom := by
  apply TensorProduct.ext'
  intro x y
  change Module.Dual k H at x y
  have ev : Module.evalEquiv k H h = (c).comp ((A).ρ h) := by
    refine LinearMap.ext fun p => ?_
    change p h = p (1 * h)
    rw [one_mul]
  rw [ev]
  change _ = (c) ((A).ρ h ((mult k H).hom.hom (x ⊗ₜ[k] y)))
  rw [← (mult k H).comm]
  change _ = (c) ((mult k H).hom.hom ((tensorAction (A) (A) (Coalgebra.comul (R := k) h))
    (x ⊗ₜ[k] y)))
  generalize Coalgebra.comul (R := k) h = t
  induction t using TensorProduct.inductionOn with
  | add _ _ a b => simp only [map_add,LinearMap.add_apply,a,b]
  | tmul a b =>
    rw [tensorAction_tmul,TensorProduct.map_tmul,product]
    change y b * x a = y (1 * b) * x (1 * a)
    rw [one_mul,one_mul]

def two : H ⊗[k] H →ₗ[k] ((M).obj ((M).obj (𝟙_ D)) ⟶ 𝟙_ D) :=
  (Linear.leftComp k (𝟙_ D) (αₗ (A) (A) (𝟙_ D)).inv).comp
    ((d.single ((A) ⊗ (A))).comp (dualPair k H))

theorem two_comul (h : H) :
    d.two (Coalgebra.comul (R := k) h) = (M).μ.app (𝟙_ D) ≫ d.functions h := by
  change (αₗ (A) (A) (𝟙_ D)).inv ≫ d.single _ (dualPair k H _) =
    ((αₗ (A) (A) (𝟙_ D)).inv ≫ mult k H ⊵ₗ (𝟙_ D)) ≫ d.single _ (Module.evalEquiv k H h)
  rw [pair_comul,assoc,d.reindex]

variable (w : d.Coherent)
include w

theorem two_tmul (x y : H) :
    d.two (x ⊗ₜ[k] y) = (M).map (d.functions y) ≫ d.functions x :=
  w.single_mul (A) (A) (Module.evalEquiv k H x) (Module.evalEquiv k H y)

theorem eta_functions (h : H) :
    (M).η.app (𝟙_ D) ≫ d.functions h = Coalgebra.counit (R := k) h • 𝟙 _ := by
  change ((λₗ[FiniteModuleRep k H] (𝟙_ D)).inv ≫ one k H ⊵ₗ (𝟙_ D)) ≫
    d.single _ (Module.evalEquiv k H h) = _
  have u : (Module.evalEquiv k H h).comp (one k H).hom.hom =
      Coalgebra.counit (R := k) h • unitFunctional k H := by
    apply LinearMap.ext
    intro v
    have t := unital (H := H) (k := k) ((𝟙_ (FiniteModuleRep k H)).ρ h v)
    rw [(one k H).comm] at t
    change (show Module.Dual k H from (one k H).hom.hom v) (1 * h) = _ at t
    rw [one_mul] at t
    exact t
  rw [assoc,d.reindex,u,map_smul,Linear.comp_smul,w.single_unit]
  rfl

end Tests
end CatLib.SchemeAction.Recognition
