/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:41:07 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedAlgebra
public import CatLib.TensorCategory.Prerequisites

/-! # Tensor generators and finite generation of the mixed coefficient algebra

A subalgebra containing the coefficients of tensor generators and of the
unit contains those of every object. Finite sums are handled by the total
identity and subquotients by exactness of the two functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient.Mixed
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
  [EssentiallySmall.{u} C] [Abelian C] [Linear k C]
  (F G : C ⥤ ModuleCat.{u} k) [F.Monoidal] [G.Monoidal]
  [HasColimit (mixedDual F G)] [PreservesFiniteLimits F]
  [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
  (B : Subalgebra k (Mixed F G))

/-- The object has all its mixed coefficients inside the chosen subalgebra. -/
def Contains (X : C) : Prop := ∀ x φ, mixedCoeff F G X x φ ∈ B

omit [Linear k C] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k] in
theorem contains_subquotient [PreservesFiniteColimits F] [PreservesFiniteLimits G]
    {X Y : C} (hY : Contains F G B Y) (h : IsSubquotientOf X Y) : Contains F G B X := by
  obtain ⟨S,i,p,hi,hp⟩ := h
  intro x φ
  obtain ⟨s,hs⟩ := (ModuleCat.epi_iff_surjective (F.map p)).mp inferInstance x
  change (F.map p).hom s = x at hs
  rw [← hs, mixedCoeff_map]
  obtain ⟨ψ,hψ⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (G.map i).hom) ((ModuleCat.mono_iff_injective _).mp inferInstance)
    ((G.map p).hom.dualMap φ)
  rw [← hψ, ← mixedCoeff_map]
  exact hY _ _

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

theorem contains_biproduct {n : ℕ} {X : Fin n → C} (h : ∀ i, Contains F G B (X i)) :
    Contains F G B (⨁ X) := by
  intro x φ
  have total : ∑ i, (F.map (biproduct.ι X i)).hom ((F.map (biproduct.π X i)).hom x) = x := by
    have t := congrArg (fun f => (F.map f).hom x) (biproduct.total (f := X))
    simp only [Functor.map_sum, F.map_comp, ModuleCat.hom_sum, LinearMap.sum_apply, F.map_id] at t
    exact t
  change mixedPairing F G (⨁ X) x φ ∈ B
  rw [← total, map_sum, LinearMap.sum_apply]
  apply B.sum_mem
  intro i _
  change mixedCoeff F G (⨁ X) ((F.map (biproduct.ι X i)).hom _) φ ∈ B
  rw [mixedCoeff_map]
  exact h i _ _

variable [∀ X, FiniteDimensional k (G.obj X)]

theorem contains_tensor {X Y : C} (hX : Contains F G B X) (hY : Contains F G B Y) :
    Contains F G B (X ⊗ Y) := by
  intro x φ
  obtain ⟨u,hu⟩ := (Functor.Monoidal.μIso F X Y).toLinearEquiv.surjective x
  change (μ F X Y).hom u = x at hu
  obtain ⟨ψ,hψ⟩ := LinearMap.dualMap_surjective_of_injective
    (f := (δ G X Y).hom) ((ModuleCat.mono_iff_injective _).mp inferInstance) φ
  obtain ⟨v,hv⟩ := (TensorProduct.dualDistribEquiv k (G.obj X) (G.obj Y)).surjective ψ
  change (TensorProduct.dualDistribEquiv k _ _).toLinearMap v = ψ at hv
  rw [TensorProduct.toLinearMap_dualDistribEquiv] at hv
  change mixedPairing F G (X ⊗ Y) x φ ∈ B
  rw [← hu, ← hψ, ← hv]
  clear hu hψ hv
  induction u using TensorProduct.inductionOn with
  | add u w hu hw =>
    rw [map_add, map_add, LinearMap.add_apply]
    exact B.add_mem hu hw
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | add v w hv hw =>
      rw [map_add, map_add, map_add]
      exact B.add_mem hv hw
    | tmul φ ψ =>
      change mixedCoeff F G _ (tensorVector F X Y x y) (tensorForm G X Y φ ψ) ∈ B
      rw [← coeff_mul]
      exact B.mul_mem (hX x φ) (hY y ψ)

variable [PreservesFiniteColimits F] [PreservesFiniteLimits G]

/-- Tensor generation implies algebra generation. -/
theorem eq_top_of_contains {P : ObjectProperty C} (hP : TensorGeneratedBy P)
    (unit : Contains F G B (𝟙_ C)) (h : ∀ X, P X → Contains F G B X) : B = ⊤ := by
  apply eq_top_iff.mpr
  intro a _
  obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
  obtain ⟨n,w,hw⟩ := hP X
  refine contains_subquotient F G B (contains_biproduct F G B ?_) hw x φ
  intro i
  induction w i with
  | nil => exact unit
  | cons Y l ih => exact contains_tensor F G B (h Y.val Y.property) ih

variable [∀ X, FiniteDimensional k (F.obj X)]

/-- Deligne's finite generation assumption makes the mixed coefficient
algebra finite type, though it need not be finite-dimensional. -/
theorem finiteType_of_tensorGenerated {P : ObjectProperty C} [Finite {X // P X}]
    (hP : TensorGeneratedBy P) : Algebra.FiniteType k (Mixed F G) := by
  let I := Option {X // P X}
  let obj : I → C := fun i => i.elim (𝟙_ C) Subtype.val
  let V (i : I) := LinearMap.range (TensorProduct.lift (mixedPairing F G (obj i)))
  obtain ⟨s,hs⟩ := Submodule.fg_iSup V (fun i => Submodule.fg_range _)
  let B := Algebra.adjoin k (s : Set (Mixed F G))
  have all (i : I) : Contains F G B (obj i) := by
    intro x φ
    have le : V i ≤ B.toSubmodule := (le_iSup V i).trans
      (hs ▸ Algebra.span_le_adjoin k (s : Set (Mixed F G)))
    exact le ⟨x ⊗ₜ[k] φ,rfl⟩
  exact ⟨⟨s,eq_top_of_contains F G B hP (all none) (fun X hX => all (some ⟨X,hX⟩))⟩⟩

end CatLib.MatrixCoefficient.Mixed
