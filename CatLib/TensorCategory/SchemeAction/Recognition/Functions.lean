/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:47:15 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.Normal

/-! # Coordinates at the unit of an equivariantization -/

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

include d in
theorem single_injective (V : FiniteModuleRep k H) : Function.Injective (d.single V) := by
  apply (injective_iff_map_eq_zero (d.single V)).mpr
  intro p hp
  apply LinearMap.ext
  intro v
  let b := (Module.evalEquiv k V.V v).smulRight (𝟙 (𝟙_ D))
  obtain ⟨t,e,_⟩ := d.universal V (𝟙_ D) b
  have h := e p
  rw [hp,comp_zero] at h
  have u := (IsTensorCategory.unit_scalars (k := k) (C := D)).injective
  exact u (show algebraMap k (End (𝟙_ D)) (p v) = algebraMap k (End (𝟙_ D)) 0 by
    rw [map_zero]
    exact congrArg End.of h.symm)

def functions : H ≃ₗ[k] ((M).obj (𝟙_ D) ⟶ 𝟙_ D) :=
  (Module.evalEquiv k H).trans
    (LinearEquiv.ofBijective (d.single (A)) ⟨d.single_injective _,projections _ (d.universal _)⟩)

theorem functions_apply (h : H) :
    d.functions h = point (k := k) h ⊵ₗ 𝟙_ D ≫ d.counit := by
  rw [counit,d.reindex,show (c).comp (point (k := k) h).hom.hom =
    (Module.evalEquiv k H) h from LinearMap.ext (point_apply h)]
  rfl

theorem functions_one : d.functions 1 = d.counit := rfl

theorem point_mul (x y : H) :
    point (k := k) x ≫ point y = point (k := k) (x * y) := by
  apply criterion
  intro p
  change (c) ((point (k := k) y).hom.hom ((point (k := k) x).hom.hom p)) = _
  rw [point_apply,point_apply]
  have eq := point_apply x ((A).ρ y p)
  rw [(point (k := k) x).comm] at eq
  change (show Module.Dual k H from (point (k := k) x).hom.hom p) (1 * y) = _ at eq
  rw [one_mul] at eq
  exact eq

theorem functions_mul (x y : H) :
    point (k := k) x ⊵ₗ 𝟙_ D ≫ d.functions y = d.functions (x * y) := by
  rw [functions_apply,functions_apply,← comp_actionHomLeft_assoc,point_mul]

end Tests
end CatLib.SchemeAction.Recognition
