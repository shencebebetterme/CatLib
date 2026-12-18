/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:05:28 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.CommMon_

public import CatLib.Models.FiniteGroupRepresentations.FunctionAlgebra
public import Mathlib.CategoryTheory.Monoidal.Internal.Module
public import CatLib.AlgebraicGeometry.CommonPoint

/-! # An equivariant point with values in the regular function algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open MonObj FiniteGroupRepresentations
open scoped TensorProduct CategoryTheory.Obj
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]

open scoped ModuleCat.MonModuleEquivalenceAlgebra in
theorem character (B : ModuleCat.{u} k) [MonObj B] [IsCommMonObj B]
    [FiniteDimensional k B] [Nontrivial B] :
    ∃ χ : B →ₗ[k] k, (∀ x : k, χ (η[B].hom x) = x) ∧
      ∀ x y : B, χ (μ[B].hom (x ⊗ₜ[k] y)) = χ x * χ y := by
  let : CommRing B := { (inferInstance : Ring B) with
    mul_comm := fun x y => congrArg (fun f => ModuleCat.Hom.hom f (y ⊗ₜ[k] x))
      (IsCommMonObj.mul_comm B) }
  obtain ⟨χ⟩ := Affine.exists_point k B
  exact ⟨χ.toLinearMap,χ.commutes,χ.map_mul⟩

/-- Evaluating a point on the inverse translates produces an equivariant algebra map. -/
theorem functions_point (A : Mon (FDRep k G)) [IsCommMonObj A.X] (nz : ¬ IsZero A.X) :
    Nonempty (A ⟶ functionAlgebra k G) := by
  let U := Action.forget (FGModuleCat k) G ⋙ (ModuleCat.isFG k).ι
  have : Nontrivial A.X := by
    by_contra! h
    apply nz
    apply (IsZero.iff_id_eq_zero _).mpr
    ext v
    exact Subsingleton.elim _ _
  let : Nontrivial (U.obj A.X) := inferInstanceAs (Nontrivial A.X)
  let : FiniteDimensional k (U.obj A.X) := inferInstanceAs (FiniteDimensional k A.X)
  let : IsCommMonObj (U.obj A.X) := Functor.isCommMonObj_obj (F := U) (M := A.X)
  obtain ⟨χ,u,m⟩ := character (U.obj A.X)
  let φ : A.X →ₗ[k] (G → k) := LinearMap.pi fun g => χ.comp (A.X.ρ g⁻¹)
  let f : A.X ⟶ functions k G :=
    { hom := InducedCategory.homMk (ModuleCat.ofHom φ)
      comm := by
        intro s
        apply InducedCategory.hom_ext
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        funext g
        change χ (A.X.ρ g⁻¹ (A.X.ρ s x)) = χ (A.X.ρ (s⁻¹ * g)⁻¹ x)
        rw [mul_inv_rev,inv_inv,map_mul]
        rfl }
  refine ⟨@Mon.Hom.mk _ _ _ A (functionAlgebra k G) f ?_⟩
  constructor
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    funext g
    change χ (A.X.ρ g⁻¹ (η[A.X].hom.hom.hom x)) = x
    have e := congrArg (fun t : (𝟙_ (FDRep k G)).V ⟶ A.X.V => t.hom.hom x) (η[A.X].comm g⁻¹)
    exact (congrArg χ e.symm).trans (u x)
  · apply Action.hom_ext
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro x y
    funext g
    have e := congrArg (fun t : (A.X ⊗ A.X).V ⟶ A.X.V => t.hom.hom (x ⊗ₜ[k] y))
      (μ[A.X].comm g⁻¹)
    exact (congrArg χ e.symm).trans (m (A.X.ρ g⁻¹ x) (A.X.ρ g⁻¹ y))

end CatLib.FusionSeries
