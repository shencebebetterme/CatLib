/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:22:09 +08:00
-/
module

public import CatLib.HopfAlgebra.Generation.LengthFiltration
public import CatLib.HopfAlgebra.SkewPrimitive
public import CatLib.HopfAlgebra.TaftWilson
public import CatLib.HopfAlgebra.PointedCoend

/-! # Coefficients of length-two comodules (EGNO 5.11.9)

For a pointed coalgebra, the first coradical stage is exactly the sum of
the coefficient spaces of comodules of length two. The diagonal and upper
right coefficients of the two-dimensional coaction in EGNO 1.9.12 realize
the grouplikes and the skew primitives respectively. Split extensions are
included, even if the coalgebra has only one grouplike.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Coalgebra finiteRational
open scoped ModuleCat TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type u} [Field k] {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
local notation "E" => WithConv.linearEquiv k (C →ₗ[k] k)

namespace RightCoaction

/-- A matrix coefficient in any coordinates belongs to the coefficient
space after a change of basis, including a change of universe. -/
theorem mem_coefficientSpace_congr {V : Type w} [AddCommGroup V] [Module k V]
    {W : Type (max u v)} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : RightCoaction k C V) (e : V ≃ₗ[k] W) (x : V) (φ : Module.Dual k V)
    {c : C} (hc : ∀ f : Module.Dual k C, φ (contract V f (ρ.coact x)) = f c) :
    c ∈ coefficientSpace E (ρ.congr e).toFiniteRightComodule := by
  let σ := ρ.congr e
  let := σ.dualModule
  have := σ.dualModule_tower
  let i : σ.toFiniteRightComodule.obj ≃ₗ[WithConv (C →ₗ[k] k)] W := LinearEquiv.refl _ _
  let t := (i.restrictScalars k).trans e.symm
  refine Submodule.subset_span ⟨t.symm x, φ.comp t.toLinearMap, fun a => ?_⟩
  change φ (e.symm (contract W a.ofConv (e.toLinearMap.rTensor C
    (ρ.coact (e.symm (e x)))))) = a.ofConv c
  rw [LinearEquiv.symm_apply_apply, contract_rTensor, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, hc]

end RightCoaction

namespace FiniteRightComodule

/-- A skew primitive and the first diagonal grouplike occur together in a
two-dimensional comodule, without any pointedness assumption. -/
theorem exists_plane_coefficients {g h : GroupLike k C} {x : C}
    (hx : IsSkewPrimitiveElem k g.val h.val x) :
    ∃ X : FiniteRightComodule k C, Module.finrank k X.obj = 2 ∧
      g.val ∈ coefficientSpace E X ∧ x ∈ coefficientSpace E X := by
  let e := (ULift.moduleEquiv : ULift.{v} (k × k) ≃ₗ[k] (k × k)).symm
  let ρ := GrouplikeExtension.coaction (g := g) (h := h) ⟨x, hx⟩
  let : FiniteDimensional k (ULift.{v} (k × k)) :=
    FiniteDimensional.of_surjective e.toLinearMap e.surjective
  refine ⟨(ρ.congr e).toFiniteRightComodule, ?_, ?_, ?_⟩
  · rw [RightCoaction.finrank_toFiniteRightComodule, ← e.finrank_eq]
    simp [Module.finrank_prod]
  · apply ρ.mem_coefficientSpace_congr e (1, 0) (LinearMap.fst k k k)
    intro f
    simp [ρ, GrouplikeExtension.coaction, GrouplikeExtension.matrix]
  · apply ρ.mem_coefficientSpace_congr e (0, 1) (LinearMap.fst k k k)
    intro f
    simp [ρ, GrouplikeExtension.coaction, GrouplikeExtension.matrix]

/-- The length-two coefficients in a pointed coalgebra span exactly the
grouplikes and skew primitives. -/
theorem iSup_length_two_coefficients_eq_firstSpan (hp : IsPointedCoalgebra k C) :
    (⨆ X : {X : FiniteRightComodule k C // ∃ s : ObjectCompositionSeries X, s.length = 2},
      coefficientSpace E X.val) = TaftWilson.firstSpan k C := by
  apply le_antisymm
  · rw [← TaftWilson.coradical_one_eq_span hp]
    refine iSup_le fun X => ?_
    obtain ⟨s, hs⟩ := X.property
    exact coefficientSpace_le_coradical s hs
  · apply Submodule.span_le.mpr
    rintro x (⟨g, rfl⟩ | ⟨g, h, hx⟩)
    · obtain ⟨X, hX, hg, _⟩ := exists_plane_coefficients (g := g) (h := g)
        (show IsSkewPrimitiveElem k g.val g.val 0 from (skewPrimitive k g.val g.val).zero_mem)
      exact le_iSup (fun X : {X : FiniteRightComodule k C //
        ∃ s : ObjectCompositionSeries X, s.length = 2} => coefficientSpace E X.val)
        ⟨X, (exists_length_iff_finrank hp X 2).mpr hX⟩ hg
    · obtain ⟨X, hX, _, hcoeff⟩ := exists_plane_coefficients (g := g) (h := h) hx
      exact le_iSup (fun X : {X : FiniteRightComodule k C //
        ∃ s : ObjectCompositionSeries X, s.length = 2} => coefficientSpace E X.val)
        ⟨X, (exists_length_iff_finrank hp X 2).mpr hX⟩ hcoeff

/-- Equivalent description using the first coradical stage. -/
theorem iSup_length_two_coefficients_eq_coradical (hp : IsPointedCoalgebra k C) :
    (⨆ X : {X : FiniteRightComodule k C // ∃ s : ObjectCompositionSeries X, s.length = 2},
      coefficientSpace E X.val) = coalgebraCoradicalFiltration k C 1 :=
  (iSup_length_two_coefficients_eq_firstSpan hp).trans
    (TaftWilson.coradical_one_eq_span hp).symm

end FiniteRightComodule
end CatLib
