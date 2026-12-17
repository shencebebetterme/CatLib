/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:40:03 +08:00
-/
module

public import CatLib.HopfAlgebra.Smash.Presentation
public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction

/-! # Restricting a smash-product representation (EGNO 7.8.32(ii))

The cross relation makes the A-action a morphism of H-modules. Restricting
to the two factors then gives an internal A-module in Rep(H).
-/

@[expose] public section
noncomputable section
namespace CatLib.SmashProductPresentation
open CategoryTheory MonoidalCategory MonObj MonoidalLeftAction FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]
    {A : FiniteModuleRep k H} [MonObj A] {B : Type*} [Ring B] [Algebra k B]
    (s : SmashProductPresentation A B)

variable (X : FiniteModuleRep k B)
local notation "U" => Functor.obj (restrict k (right s)) X

/-- Restriction to A, viewed as a morphism for the diagonal action. -/
def actionHom : tensor A U ⟶ U where
  hom := ModuleCat.ofHom (TensorProduct.lift (X.ρ.toLinearMap.comp s.left))
  comm h z := by
    let act := TensorProduct.lift (X.ρ.toLinearMap.comp s.left)
    change act ((tensor A U).ρ h z) = X.ρ (s.right h) (act z)
    change (act.comp ((tensor A U).ρ h)) z = ((X.ρ (s.right h)).comp act) z
    apply LinearMap.congr_fun _ z
    apply TensorProduct.ext'
    intro a x
    let r := Coalgebra.Repr.arbitrary k h
    change act ((tensor A U).ρ h (a ⊗ₜ[k] x)) =
      (X.ρ (s.right h) * X.ρ (s.left a)) x
    rw [tensor_ρ_apply_tmul, ← map_mul, s.cross h a r, ← r.eq, map_sum, map_sum, map_sum,
      LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_mul, TensorProduct.map_tmul]
      rfl

/-- The two algebra identities are exactly the module axioms. -/
@[instance_reducible]
def action : ModObj A U where
  smul := s.actionHom X
  one_smul := by
    apply FiniteModuleRep.Hom.ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro (r : k) x
    change X.ρ (s.left (η[A].hom.hom r)) x = r • x
    have eq : η[A].hom.hom r = r • η[A].hom.hom (1 : k) :=
      (congrArg η[A].hom.hom (mul_one r)).symm.trans (map_smul η[A].hom.hom r (1 : k))
    rw [eq, map_smul, s.left_one, map_smul, map_one]
    rfl
  mul_smul := by
    apply FiniteModuleRep.Hom.ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro a b x
    change X.ρ (s.left (μ[A].hom.hom (a ⊗ₜ[k] b))) x =
      X.ρ (s.left a) (X.ρ (s.left b) x)
    rw [s.left_mul, map_mul]
    rfl

/-- Keep both actions of a smash-product representation. -/
def toInternal : FiniteModuleRep k B ⥤ LeftActionModules (FiniteModuleRep k H) A where
  obj Y := by
    letI := s.action Y
    exact LeftActionModules.ofAction ((restrict k s.right).obj Y)
  map f := {
    f := (restrict k s.right).map f
    h := by
      apply FiniteModuleRep.Hom.ext
      apply ModuleCat.hom_ext
      apply TensorProduct.ext'
      intro a x
      exact (f.comm (s.left a) x).symm }
  map_id _ := rfl
  map_comp _ _ := rfl

end CatLib.SmashProductPresentation
