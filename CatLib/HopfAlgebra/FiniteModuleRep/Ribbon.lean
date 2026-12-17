/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:51:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RibbonEquations
public import CatLib.HopfAlgebra.FiniteModuleRep.Braided
public import CatLib.HopfAlgebra.FiniteModuleRep.DualEvaluation
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual
public import CatLib.HopfAlgebra.ModuleRep.DrinfeldTensor
public import CatLib.TensorCategory.Ribbon.Basic

/-! # Ribbon elements act on finite-dimensional representations

For EGNO's coproduct convention it is the inverse of the ribbon element
that gives the twist. The algebra itself can be infinite dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory MonoidalCategory TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k H : Type*} [Field k] [Ring H]

section Algebra
variable [Algebra k H]

/-- A central element acts as a natural endomorphism of the identity. -/
def centralAction (a : H) (ha : ∀ h : H, Commute a h) :
    𝟭 (FiniteModuleRep k H) ⟶ 𝟭 (FiniteModuleRep k H) where
  app X := ⟨ModuleCat.ofHom (X.ρ a), fun h x =>
    LinearMap.congr_fun ((ha h).map X.ρ).eq x⟩
  naturality _ _ f := hom_ext (ModuleCat.hom_ext (LinearMap.ext fun x => (f.comm a x).symm))

/-- A central unit acts as a natural automorphism. -/
def centralAut (u : Hˣ) (hu : ∀ h : H, Commute u.val h) :
    𝟭 (FiniteModuleRep k H) ≅ 𝟭 (FiniteModuleRep k H) where
  hom := centralAction u.val hu
  inv := centralAction u.inv (fun h => (hu h).units_inv_left)
  hom_inv_id := by
    ext X : 2
    apply hom_ext
    apply ModuleCat.hom_ext
    change X.ρ u.inv * X.ρ u.val = 1
    rw [← map_mul, u.inv_val, map_one]
  inv_hom_id := by
    ext X : 2
    apply hom_ext
    apply ModuleCat.hom_ext
    change X.ρ u.val * X.ρ u.inv = 1
    rw [← map_mul, u.val_inv, map_one]

end Algebra

variable [HopfAlgebra k H] (q : QuasitriangularStructure k H)

/-- For the restricted braiding the double crossing acts by R₂₁ R. -/
theorem doubleBraiding_hom (X Y : FiniteModuleRep k H) :
    letI := braidedCategory q
    (doubleBraiding X Y).hom.hom.hom = X.tensorAction Y (q.flipped * q.R).val := by
  let := braidedCategory q
  exact LinearMap.ext (ModuleRep.doubleBraiding_action q X.asModuleRep Y.asModuleRep)

/-- Test balancing, in the action of a unit on the underlying spaces. -/
theorem balancing_iff_action (θ : 𝟭 (FiniteModuleRep k H) ≅ 𝟭 _) (a : H)
    (acts : ∀ X, (θ.hom.app X).hom.hom = X.ρ a) (X Y : FiniteModuleRep k H) :
    letI := braidedCategory q
    θ.hom.app (X ⊗ Y) = (doubleBraiding X Y).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) ↔
      X.tensorAction Y (Coalgebra.comul (R := k) a) =
        X.tensorAction Y ((a ⊗ₜ[k] a) * (q.flipped * q.R).val) := by
  let := braidedCategory q
  rw [← tensor_ρ, map_mul, tensorAction_tmul]
  change _ ↔ (tensor X Y).ρ a = TensorProduct.map (X.ρ a) (Y.ρ a) ∘ₗ _
  rw [← acts, ← acts, ← acts]
  rw [← doubleBraiding_hom q X Y]
  exact ⟨fun h => congrArg (fun f => f.hom.hom) h, fun h => hom_ext (ModuleCat.hom_ext h)⟩

end FiniteModuleRep

namespace QuasitriangularStructure.RibbonElement
open CategoryTheory MonoidalCategory FiniteModuleRep HopfAlgebra
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {q : QuasitriangularStructure k H}

/-- EGNO 8.11.2 with the p. 221 correction. The twist acts by v⁻¹. -/
def toRibbonStructure (r : q.RibbonElement) :
    letI := braidedCategory q
    letI := rigidCategory q.antipode_bijective
    RibbonStructure (FiniteModuleRep k H) := by
  letI := braidedCategory q
  letI := rigidCategory q.antipode_bijective
  let e := centralAut (k := k) r.v⁻¹ (fun h => (r.central h).units_inv_left)
  refine { θ := e, tensor := fun X Y => (balancing_iff_action q e r.v.inv (fun _ => rfl) X Y).2 ?_,
           ribbon := fun X => ?_ }
  · exact congrArg (X.tensorAction Y) ((q.ribbon_comul_iff r.v r.central).1 r.comul_eq)
  · apply hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (φ : Module.Dual k X.V) => LinearMap.ext fun (x : X.V) => ?_
    exact (rightAdjointMate_apply (e.hom.app X) φ x).trans
      (congrArg (fun a => φ (X.ρ a x)) (antipode_inv_of_fixed r.v r.antipode_eq).symm)

@[simp] theorem toRibbonStructure_hom_app (r : q.RibbonElement) (X : FiniteModuleRep k H) :
    letI := braidedCategory q
    letI := rigidCategory q.antipode_bijective
    (r.toRibbonStructure.θ.hom.app X).hom.hom = X.ρ r.v.inv := rfl

end QuasitriangularStructure.RibbonElement
end CatLib
