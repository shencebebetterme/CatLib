/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:11:26 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
public import CatLib.FusionCategory.Center.IdentityAut
public import CatLib.FusionCategory.Center.UnitLiftTensor
public import CatLib.FusionCategory.Dimension.PivotalSlope
public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Witt.SimplePairs

/-! # Pivots and trivial groups of invertibles

In a nondegenerate braided fusion category the monodromy isomorphism identifies
the group acting on pivots with the group of invertible objects. In an arbitrary
fusion category, the slope gives an invertible object of the center.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Inverting a tensor automorphism also inverts its central lift of the unit. -/
theorem TensorIdentityAut.isTensorInvertible_centralUnit {C : Type*} [Category* C]
    [MonoidalCategory C] (s : TensorIdentityAut C) : IsTensorInvertible s.centralUnit := by
  refine ⟨(s⁻¹).centralUnit, ⟨centralUnitMulIso _ _ ≪≫ ?_⟩, ⟨centralUnitMulIso _ _ ≪≫ ?_⟩⟩
  · rw [mul_inv_cancel]
    exact centralUnitOneIso
  · rw [inv_mul_cancel]
    exact centralUnitOneIso

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]

include k in
/-- A pivot is spherical if the center has no nontrivial invertibles.
Indeed the central lift of the slope must be isomorphic to the unit. -/
theorem spherical_of_trivial_center_invertibles [FusionCategory k C]
    (h : ∀ Z : Center C, IsTensorInvertible Z → Nonempty (Z ≅ 𝟙_ (Center C)))
    (p : PivotalStructure C) : p.IsSpherical := by
  let s := pivotalSlopeAut k p
  obtain ⟨e⟩ := h s.centralUnit s.isTensorInvertible_centralUnit
  have hs : pivotalSlopeAut k p = 1 :=
    eq_of_centralUnit_iso (k := k) s 1 (e ≪≫ centralUnitOneIso.symm)
  intro X
  apply (TensorCategory.unitEndEquiv C k).symm.injective
  change pivotalDimension k p X = pivotalDimension k p (Xᘁ : C)
  rw [← pivotalSlopeAut_trace, hs, one_app, Category.id_comp]
  rfl

include k in
/-- When the Müger center and the group of invertibles are both trivial,
any two pivotal structures coincide. -/
theorem subsingleton_pivotal_of_trivial_invertibles [CharZero k] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)
    (h : ∀ X : C, IsTensorInvertible X → Nonempty (X ≅ 𝟙_ C)) :
    Subsingleton (PivotalStructure C) := by
  have eq (u : (Skeleton C)ˣ) : u = 1 := by
    apply Units.ext
    exact (toSkeleton_fromSkeleton_obj u.val).symm.trans
      (toSkeleton_eq_toSkeleton_iff.mpr (h _ (invertibleRepresentative u)))
  constructor
  intro p q
  let e := (monodromyEquiv k nd).toEquiv.trans p.parameterize
  exact e.symm.injective ((eq _).trans (eq _).symm)

namespace Witt.Product
universe u
variable {K : Type u} [Field K] [IsAlgClosed K] [CharZero K] {X Y Z : Model K}

/-- A Deligne product of two categories with trivial groups of invertibles
also has trivial group of invertibles. A simple pair of dimension one has
both factors of dimension one. -/
theorem trivial_invertibles (w : Product X Y Z)
    (hx : ∀ U : X.C, IsTensorInvertible U → Nonempty (U ≅ 𝟙_ X.C))
    (hy : ∀ V : Y.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ Y.C)) :
    ∀ W : Z.C, IsTensorInvertible W → Nonempty (W ≅ 𝟙_ Z.C) := by
  intro W hw
  let := FusionCategory.simpleUnit (C := Z.C) K
  let := hw.simple
  let l := SimpleClass.of W
  obtain ⟨⟨i,j⟩, e⟩ := w.simplePairs.1.surjective l
  let a : l.rep ≅ w.F.obj i.rep ⊗ w.G.obj j.rep :=
    eqToIso (congrArg SimpleClass.rep e.symm) ≪≫ w.simplePairs.2 i j
  have dim := fusionFPDim_rep_of_invertible K l (hw.of_iso (SimpleClass.repOfIso W).symm)
  rw [fusionFPDim_iso K a, fusionFPDim_tensor,
    fusionFPDim_map K w.F (fun U V => (Functor.Monoidal.μIso w.F U V).symm)
      (Functor.Monoidal.εIso w.F).symm,
    fusionFPDim_map K w.G (fun U V => (Functor.Monoidal.μIso w.G U V).symm)
      (Functor.Monoidal.εIso w.G).symm] at dim
  have sq := congrArg (· ^ 2) dim
  rw [mul_pow, one_pow] at sq
  have l₁ := one_le_fusionFPDim_sq K i
  have l₂ := one_le_fusionFPDim_sq K j
  obtain ⟨a₁⟩ := hx i.rep (tensorInvertible_of_fusionFPDim_sq K i
    (le_antisymm ((le_mul_of_one_le_right (sq_nonneg _) l₂).trans sq.le) l₁))
  obtain ⟨a₂⟩ := hy j.rep (tensorInvertible_of_fusionFPDim_sq K j
    (le_antisymm ((le_mul_of_one_le_left (sq_nonneg _) l₁).trans sq.le) l₂))
  let u := w.F.mapIso a₁ ≪≫ (Functor.Monoidal.εIso w.F).symm
  let v := w.G.mapIso a₂ ≪≫ (Functor.Monoidal.εIso w.G).symm
  exact ⟨(SimpleClass.repOfIso W).symm ≪≫ a ≪≫ whiskerRightIso u _ ≪≫ λ_ _ ≪≫ v⟩

end Witt.Product
end CatLib
