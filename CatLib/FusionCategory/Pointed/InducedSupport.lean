/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:31:43 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.EtaleSupport

/-! # Invertible support of an induced unit

The invertible summands of an induced tensor unit are exactly the
invertible objects sent to the tensor unit. This only uses the Hom bijection,
so the tensor functor need not be linear, additive or dominant.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory MonoidalCategory PointedBraiding
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [BraidedCategory C]
    {F : C ⥤ D} {R : D ⥤ C} (a : F ⊣ R)
    {A : C} [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

include a in
/-- Membership in the support is detected by the size of the corresponding
Hom set. The target need not carry zero morphisms. -/
theorem mem_invertibleSupport_rightAdjoint_iff {Y : D} (u : A ≅ R.obj Y)
    (x : (Skeleton C)ˣ) : x ∈ h.invertibleSupport ↔ Nontrivial (F.obj (rep x) ⟶ Y) := by
  rw [h.mem_invertibleSupport, ← nontrivial_iff_exists_ne]
  exact ((Iso.homCongr (Iso.refl (rep x)) u).trans (a.homEquiv _ _).symm).nontrivial_congr

variable [Preadditive D] [Limits.HasKernels D] [MonoidalCategory D]
  [Simple (𝟙_ D)] [F.Monoidal]

include a in
/-- The support of a connected étale algebra presented as the image
of the unit under the right adjoint of a tensor functor. -/
theorem invertibleSupport_inducedUnit (u : A ≅ R.obj (𝟙_ D)) :
    h.invertibleSupport = (Units.map (Skeleton.monoidHom F)).ker := by
  ext x
  let := ((invertible x).map F).simple
  rw [h.mem_invertibleSupport_rightAdjoint_iff a u, MonoidHom.mem_ker]
  refine Iff.trans ?_ (Units.ext_iff.trans toSkeleton_eq_toSkeleton_iff).symm
  exact nontrivial_hom_simple_iff

end CatLib.IsConnectedEtaleAlgebraObject
