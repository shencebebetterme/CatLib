/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 00:55:29 +08:00
-/
module

public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.TensorCategory.Condensation.Fusion
public import CatLib.TensorCategory.Condensation.LocalBraiding
public import CatLib.TensorCategory.Braided.Fusion

/-! # The braided fusion category of local modules

Locality is detected on the simple constituents of a module. Its simple
support is closed under tensor products, so FP balance gives dual closure.
This realizes `C_A⁰` as a fusion subcategory with its quotient braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- A jointly monic family of maps to local modules detects locality. -/
theorem isLocalModule_of_jointlyMonic {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] {M : RightModules A} {J : Type*} {N : J → RightModules A}
    (p : ∀ j, M ⟶ N j) (joint : ∀ {T : C} (a b : T ⟶ M.A),
      (∀ j, a ≫ (p j).f = b ≫ (p j).f) → a = b) (loc : ∀ j, IsLocalModule A (N j)) :
    IsLocalModule A M := by
  apply joint
  intro j
  rw [Category.assoc, ← RightModules.hom_comm A (p j), ← doubleBraiding_naturality_left_assoc,
    loc j]

namespace LocalModules
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [BraidedCategory C] (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- The closed set of labels for `C_A⁰` consists precisely of local simple right modules. -/
def simpleSupport :
    letI := RightModules.fusion k A h
    ClosedSimpleClasses k (RightModules A) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  apply ClosedSimpleClasses.ofTensorClosed k (fun i => IsLocalModule A i.rep)
  · let e := fusionUnitClassRepIso (C := RightModules A) k
    let : Mono e.hom.f := (rightModuleMonad A).forget.map_mono e.hom
    exact isLocalModule_of_mono e.hom (ObjectProperty.prop_unit (IsLocalModule A))
  · intro i j l hi hj nz
    obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero nz)
    let : Mono f := mono_of_nonzero_from_simple hf
    let : Mono f.f := (rightModuleMonad A).forget.map_mono f
    exact isLocalModule_of_mono f (ObjectProperty.prop_tensor hi hj)

/-- A module is local exactly when each simple constituent is local. -/
theorem property_eq :
    letI := RightModules.fusion k A h
    IsLocalModule A = (simpleSupport k A h).property := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  funext M
  apply propext
  constructor
  · intro hm i ⟨f, hf⟩
    let : Mono f := mono_of_nonzero_from_simple hf
    let : Mono f.f := (rightModuleMonad A).forget.map_mono f
    exact isLocalModule_of_mono f hm
  · intro support
    obtain ⟨n, v, ⟨e⟩⟩ := (RightModules.semisimple_of_fusion k h.1.2 M).exists_rep_decomposition
    let V (j : Fin n) := (v j).rep
    let U := (rightModuleMonad A).forget
    apply isLocalModule_of_jointlyMonic (fun j => e.hom ≫ biproduct.π V j)
    · intro T a b components
      apply (cancel_mono (U.map e.hom)).mp
      apply (isLimitOfPreserves U (biproduct.isLimit V)).hom_ext
      rintro ⟨l⟩
      change (a ≫ e.hom.f) ≫ (biproduct.π V l).f = (b ≫ e.hom.f) ≫ (biproduct.π V l).f
      rw [Category.assoc, Category.assoc]
      exact components l
    · intro j
      apply support (v j)
      refine ⟨biproduct.ι V j ≫ e.inv, ?_⟩
      intro zero
      have z : biproduct.ι V j = 0 := (cancel_mono e.inv).mp (by simpa using zero)
      exact id_nonzero (V j) (by simpa [z] using (biproduct.ι_π_self V j).symm)

/-- The fusion structure on `C_A⁰` uses its existing relative tensor product
and the braiding descended from `C`. -/
@[instance_reducible] def braidedFusion : BraidedFusionCategory k (LocalModules A) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := (simpleSupport k A h).fusionCategoryOfProperty k (IsLocalModule A) (property_eq k A h)
  exact BraidedFusionCategory.ofExisting k _

end LocalModules
end CatLib
