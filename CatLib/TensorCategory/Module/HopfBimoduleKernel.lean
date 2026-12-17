/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:17:45 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleTensor

/-! # Hopf bimodules as left-exact kernels (erratum to EGNO 7.18.2)

For a kernel `M`, the functor evaluated at `Y` represents
`X ↦ Hom(X ⊠ ᘁY, M)`. In particular the regular module represents the
identity. On Hopf bimodules this description takes the product to composition
in the order `Γ(M) ∘ Γ(N)`, with tensorator given by the associator of `C`.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
variable (ex : IsExactModuleAction E C) (J : C × C ⥤ E)
  (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
local notation "K" => comparisonEquivalence h ex J e
local notation "B" => Modules h

/-- The left-exact endofunctor associated to a Hopf bimodule. -/
def kernel : B ⥤ C ⥤ C := (K).inverse ⋙ tensoringLeft C

omit [LinearModuleCategory E C k] in
theorem kernel_leftExact (M : B) : PreservesFiniteLimits ((kernel h ex J e).obj M) := by
  let V := (K).inverse.obj M
  let := (tensorLeftAdjunction V (Vᘁ : C)).isRightAdjoint
  exact inferInstanceAs (PreservesFiniteLimits (tensorLeft ((K).inverse.obj M)))

/-- Uncurry the kernel along the exterior product before applying rigidity. -/
def uncurryKernel (M : B) (X Y : C) :
    (J.obj (X,Y) ⟶ M.A) ≃ (X ⊗ Y ⟶ (K).inverse.obj M) :=
  (Iso.homCongr (Iso.refl _) (((rightModuleMonad (endAlgebra (h (𝟙_ C))).X).forget).mapIso
    ((K).counitIso.app M).symm)).trans
      (((h ((K).inverse.obj M)).homEquiv).trans
        (Iso.homCongr (e.app (X,Y)) (Iso.refl _)))

omit [LinearModuleCategory E C k] in
/-- Naturality of the uncurry bijection in both entries of a pure tensor. -/
theorem uncurryKernel_natural (M : B) {X X' Y Y' : C} (a : X' ⟶ X) (b : Y' ⟶ Y)
    (f : J.obj (X,Y) ⟶ M.A) :
    uncurryKernel h ex J e M X' Y' (J.map (a,b) ≫ f) =
      (a ⊗ₘ b) ≫ uncurryKernel h ex J e M X Y f := by
  have eq : (a ⊗ₘ b) ≫ e.inv.app (X,Y) =
      e.inv.app (X',Y') ≫ J.map (a,b) ⊵ₗ (𝟙_ C) := e.inv.naturality (show (X',Y') ⟶ (X,Y) from (a,b))
  let g := ((K).counitIso.inv.app M).f
  let r := h ((K).inverse.obj M)
  change e.inv.app (X',Y') ≫ r.homEquiv (𝟙 _ ≫ (J.map (a,b) ≫ f) ≫ g) ≫ 𝟙 _ =
    (a ⊗ₘ b) ≫ e.inv.app (X,Y) ≫ r.homEquiv (𝟙 _ ≫ f ≫ g) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id, Category.assoc, r.homEquiv_comp]
  rw [← Category.assoc, eq, Category.assoc]
  rfl

/-- Kernel formula in the corrected left-exact convention. -/
def kernelHom (M : B) (X Y : C) :
    (J.obj (X, ᘁY) ⟶ M.A) ≃ (X ⟶ ((kernel h ex J e).obj M).obj Y) :=
  (uncurryKernel h ex J e M X (ᘁY)).trans (tensorRightHomEquiv X (ᘁY) Y _)

omit [LinearModuleCategory E C k] in
/-- Naturality of the representing bijection in its test object. -/
theorem kernelHom_natural_left (M : B) {X X' Y : C} (a : X' ⟶ X)
    (f : J.obj (X, ᘁY) ⟶ M.A) :
    kernelHom h ex J e M X' Y (J.map (show (X', ᘁY) ⟶ (X, ᘁY) from (a, 𝟙 _)) ≫ f) =
      a ≫ kernelHom h ex J e M X Y f := by
  simp only [kernelHom, Equiv.trans_apply]
  rw [uncurryKernel_natural h ex J e M a (𝟙 (ᘁY : C)) f, tensorHom_id]
  change (tensorRightHomEquiv X' (ᘁY : C) Y ((K).inverse.obj M))
      (a ▷ (ᘁY : C) ≫ uncurryKernel h ex J e M X (ᘁY) f) =
    a ≫ tensorRightHomEquiv X (ᘁY : C) Y ((K).inverse.obj M)
      (uncurryKernel h ex J e M X (ᘁY) f)
  apply (tensorRightHomEquiv X' (ᘁY : C) Y ((K).inverse.obj M)).symm.injective
  rw [Equiv.symm_apply_apply, tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]

private theorem curry_mate {X V Y Z : C} (b : Y ⟶ Z) (f : X ⊗ (ᘁY : C) ⟶ V) :
    tensorRightHomEquiv X (ᘁZ : C) Z V (X ◁ (ᘁb) ≫ f) =
      tensorRightHomEquiv X (ᘁY : C) Y V f ≫ V ◁ b := by
  simp only [tensorRightHomEquiv, Equiv.coe_fn_mk, comp_whiskerRight, Category.assoc]
  rw [← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    coevaluation_comp_leftAdjointMate, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]

omit [LinearModuleCategory E C k] in
/-- Naturality in the argument of the left-exact endofunctor. -/
theorem kernelHom_natural_right (M : B) {X Y Z : C} (b : Y ⟶ Z)
    (f : J.obj (X, ᘁY) ⟶ M.A) :
    kernelHom h ex J e M X Z (J.map (show (X, ᘁZ) ⟶ (X, ᘁY) from (𝟙 _, ᘁb)) ≫ f) =
      kernelHom h ex J e M X Y f ≫ ((kernel h ex J e).obj M).map b := by
  simp only [kernelHom, Equiv.trans_apply]
  rw [uncurryKernel_natural h ex J e M (𝟙 X) (ᘁb) f, id_tensorHom]
  exact curry_mate (k := k) b (uncurryKernel h ex J e M X (ᘁY) f)

/-- The product of kernels is composition, in the ordinary functional order. -/
def kernelProduct :
    letI := monoidalCategory h ex J e
    ∀ M N : B, (kernel h ex J e).obj (M ⊗ N) ≅
      (kernel h ex J e).obj N ⋙ (kernel h ex J e).obj M :=
  letI := monoidalCategory h ex J e
  fun M N => (tensoringLeft C).mapIso ((K).unitIso.app _).symm ≪≫
    tensorLeftTensor ((K).inverse.obj M) ((K).inverse.obj N)

/-- The internal endomorphism algebra is the identity kernel. -/
def kernelRegular :
    (kernel h ex J e).obj (RightModules.regular (endAlgebra (h (𝟙_ C))).X) ≅ 𝟭 C :=
  (kernel h ex J e).mapIso (comparisonGeneratorIso h).symm ≪≫
    (tensoringLeft C).mapIso ((K).unitIso.app (𝟙_ C)).symm ≪≫ leftUnitorNatIso C

/-- Under the kernel identification, the comparison sends `V` to `V ⊗ −`. -/
def comparisonKernel : comparison h ⋙ kernel h ex J e ≅ tensoringLeft C :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (K).unitIso.symm _ ≪≫
    Functor.leftUnitor _

/-- Both free-module constructions give the same family of kernels. -/
def leftKernel : freeLeft h J ⋙ kernel h ex J e ≅ tensoringLeft C :=
  Functor.isoWhiskerRight (freeLeftIso h J e) _ ≪≫ comparisonKernel h ex J e

/-- The second free-module construction corresponds to left tensoring as well. -/
def rightKernel : freeRight h J ⋙ kernel h ex J e ≅ tensoringLeft C :=
  Functor.isoWhiskerRight (freeRightIso h J e) _ ≪≫ comparisonKernel h ex J e

end CatLib.HopfBimodule
