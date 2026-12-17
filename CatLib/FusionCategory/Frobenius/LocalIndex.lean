/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 09:56:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RestrictionIndex
public import CatLib.FusionCategory.Frobenius.LocalComponentDimension
public import CatLib.FusionCategory.Witt.InternalEndSeparability
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.FusionCategory.Dimension.Commuting

/-! # Normalized component masses in Corollary 10.4

The internal end for the restricted action maps into the ambient internal
end as a unital subalgebra. Applying the restriction matrix argument to
this inclusion avoids choosing a model for the induced module category.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter ModuleInternalHom
open scoped MonoidalLeftAction Classical CatLib.SerreSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

universe v u w
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]

theorem internalEnd_connected {J : M} [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    Module.finrank ℂ (𝟙_ C ⟶ H) = 1 := by
  let : (actionRight C J).Additive := Functor.additive_of_preserves_binary_products _
  rw [(actingHomLinearEquiv ℂ a (𝟙_ C)).finrank_eq,
    (Linear.homCongr ℂ (λₗ[C] J) (Iso.refl J)).finrank_eq, finrank_endomorphism_simple_eq_one]

variable [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)

def restrictedHom {J K : M} {H : C} (a : ModuleInternalHom C J K H) :
    let := RestrictAction.action E.property.ι M
    ModuleInternalHom E.Category J K (projected E H) := by
  let := RestrictAction.action E.property.ι M
  exact {
    homEquiv := fun {U} => (projectionEquiv E U H).trans a.homEquiv
    homEquiv_comp := by
      intro U V f g
      change a.homEquiv ((f.hom ≫ g.hom) ≫ (E.supportedPart H).ι) =
        f.hom ⊵ₗ J ≫ a.homEquiv (g.hom ≫ (E.supportedPart H).ι)
      rw [Category.assoc, a.homEquiv_comp]
      rfl }

omit [Abelian M] [Linear ℂ M] [LinearModuleCategory C M ℂ] [Fintype (SimpleClass C)] in
private theorem composition_natural {J : M} {H X : C} (a : ModuleInternalHom C J J H)
    (i : X ⟶ H) :
    a.homEquiv ((i ⊗ₘ i) ≫ composition a a a) =
      (αₗ X X J).hom ≫ X ⊴ₗ (i ⊵ₗ J ≫ a.eval) ≫ i ⊵ₗ J ≫ a.eval := by
  refine (show a.homEquiv ((i ⊗ₘ i) ≫ composition a a a) =
    ((i ⊗ₘ i) ≫ composition a a a) ⊵ₗ J ≫ a.eval from a.homEquiv_eq _).trans ?_
  rw [comp_actionHomLeft, Category.assoc, composition_eval]
  have nat := actionAssocIso_hom_naturality i i (𝟙 J)
  simp only [actionHom_def, actionHomRight_id, Category.comp_id] at nat
  rw [← Category.assoc, nat]
  simp only [Category.assoc, actionHomRight_comp]
  rw [← action_exchange_assoc, ← action_exchange_assoc]

omit [Abelian M] [Linear ℂ M] [LinearModuleCategory C M ℂ] in
/-- The inclusion of the supported part preserves both internal identity
and internal composition. -/
theorem projected_isMonHom {J : M} {H : C} (a : ModuleInternalHom C J J H) :
    let := RestrictAction.action E.property.ι M
    let B := E.property.ι.mapMon.obj (endAlgebra (restrictedHom E a))
    let i : B.X ⟶ (endAlgebra a).X := (E.supportedPart H).ι
    IsMonHom i := by
  intro act B i
  let b := restrictedHom E a
  let p := E.supportedPart H
  have ev : b.eval = p.ι ⊵ₗ J ≫ a.eval := by
    change a.homEquiv (𝟙 p.obj ≫ p.ι) = _
    rw [Category.id_comp]
    exact a.homEquiv_eq _
  constructor
  · change (𝟙 _ ≫ (identity b).hom) ≫ p.ι = identity a
    rw [Category.id_comp]
    apply a.homEquiv.injective
    change b.homEquiv (identity b) = a.homEquiv (identity a)
    rw [identity, identity, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      RestrictAction.unit_hom]
    change 𝟙 _ ⊵ₗ J ≫ _ = _
    simp
  · change (𝟙 _ ≫ (composition b b b).hom) ≫ p.ι = (p.ι ⊗ₘ p.ι) ≫ composition a a a
    rw [Category.id_comp]
    apply a.homEquiv.injective
    refine Eq.trans ?_ (composition_natural a p.ι).symm
    change b.homEquiv (composition b b b) = _
    rw [composition, Equiv.apply_symm_apply, RestrictAction.assoc_hom]
    change (𝟙 _ ⊵ₗ J ≫ (αₗ p.obj p.obj J).hom) ≫ p.obj ⊴ₗ b.eval ≫ b.eval = _
    rw [ev]
    simp

/-- The first equality of (10.7) yields an integral index with controlled
conjugates. This works even if the ambient action is decomposable. -/
theorem projected_index {J : M} [Simple J] {H : M → C}
    (a : ∀ Y, ModuleInternalHom C J Y (H Y)) (ss : ∀ Y : M, IsFiniteSemisimple Y) :
    IndexSpectrum (fusionFPDim ℂ (H J) / fusionFPDim ℂ (E.supportedPart (H J)).obj) := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let A := endAlgebra (a J)
  let b := fun Y => restrictedHom E (a Y)
  let D := endAlgebra (b J)
  let B := E.property.ι.mapMon.obj D
  let i : B.X ⟶ A.X := (E.supportedPart (H J)).ι
  let : IsMonHom i := projected_isMonHom E (a J)
  have sepA : IsSeparableAlgebraObject A.X := separable_endAlgebra ℂ a ss
  have sepB : IsSeparableAlgebraObject B.X := (separable_endAlgebra ℂ b ss).map E.property.ι D.X
  have dim : Module.finrank ℂ (𝟙_ C ⟶ B.X) = 1 :=
    (tensorUnitHomEquiv (k := ℂ) E.property.ι E.property.fullyFaithfulι D.X).finrank_eq.symm.trans
      (internalEnd_connected (b J))
  let := RightModules.simple_regular_of_finrank_one ℂ B.X
    (RightModules.semisimple_of_fusion ℂ sepB _) dim
  let := RightModules.simple_regular_of_finrank_one ℂ A.X
    (RightModules.semisimple_of_fusion ℂ sepA _) (internalEnd_connected (a J))
  exact RestrictionIndex.spectrum (A := A.X) (B := B.X) i

variable [FiniteAbelianCategory ℂ M] [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)

/-- The normalized FP mass of the component of the restriction containing J. -/
def normalizedMass (d : M → ℝ) (J : M) [Simple J] : ℝ := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let P := orbit E.Category J
  let := (orbitStructure E.Category ss J).1
  let := SimpleClass.fintype ℂ P.FullSubcategory
  exact mass (fun K : P.FullSubcategory => d K.obj) / E.fpDim

include hd irr ss norm in
theorem normalizedMass_formula (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    normalizedMass E ss d J = fusionFPDim ℂ H / fusionFPDim ℂ (E.supportedPart H).obj ∧
    (normalizedMass E ss d J = 1 ↔ E.property H) := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let P := orbit E.Category J
  let := fullSubcategoryAction P (stable E.Category J)
  let := (stable E.Category J).linearModuleCategory ℂ
  obtain ⟨fin, sem, _⟩ := orbitStructure E.Category ss J
  let := SimpleClass.fintype ℂ P.FullSubcategory
  let : Nonempty (SimpleClass P.FullSubcategory) := ⟨SimpleClass.of (base E.Category J)⟩
  have ind := orbitIndecomposable E.Category ss J
  obtain ⟨t, ⟨ht, nt⟩, _⟩ := existsUnique_moduleFPDimension ℂ ind sem
  have cmp := proposition10_1 E hd irr ss norm J a t ht nt
  dsimp only [normalizedMass]
  constructor
  · erw [cmp.mass_formula]
    rw [mul_div_assoc E.fpDim, mul_div_cancel_left₀ _ E.fpDim_pos.ne']
  · erw [div_eq_one_iff_eq E.fpDim_pos.ne', ← cmp.mass_eq, generated_le_iff]

include hd irr ss norm in
theorem normalizedMass_spectrum (J : M) [Simple J] :
    IndexSpectrum (normalizedMass E ss d J) := by
  let a := fun Y => fusionWitness (C := C) ℂ J Y
  rw [(normalizedMass_formula E hd irr ss norm J (a J)).1]
  exact projected_index E a ss

include hd irr ss norm in
/-- Corollary 10.4, the FP ratio, integrality, and gap for one component. -/
theorem corollary10_4 (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    let q := normalizedMass E ss d J
    q = fusionFPDim ℂ H / fusionFPDim ℂ (E.supportedPart H).obj ∧
    IsIntegral ℤ q ∧ (q = 1 ↔ E.property H) ∧ (¬ E.property H → 2 ≤ q) := by
  obtain ⟨e, iff⟩ := normalizedMass_formula E hd irr ss norm J a
  have h := normalizedMass_spectrum E hd irr ss norm J
  exact ⟨e, h.integral, iff, fun n => h.gap.resolve_left (n ∘ iff.mp)⟩

include hd irr ss norm in
/-- Equation (10.8) for any nonempty list of components, allowing repetitions. -/
theorem corollary10_4_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (J : ι → M) [∀ i, Simple (J i)] :
    let q := ∑ i ∈ s, normalizedMass E ss d (J i)
    IsIntegral ℤ q ∧ (q < 4 → ∃ n : ℕ, 3 ≤ n ∧ q = 4 * Real.cos (Real.pi / n) ^ 2) := by
  have h := IndexSpectrum.sum hs (f := fun i => normalizedMass E ss d (J i))
    (fun i _ => normalizedMass_spectrum E hd irr ss norm (J i))
  exact ⟨h.integral, h.jones⟩

end CatLib.Frobenius.Local
