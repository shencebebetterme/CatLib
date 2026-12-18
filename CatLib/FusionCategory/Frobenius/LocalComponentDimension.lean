/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:30:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalProjection
public import CatLib.FusionCategory.Frobenius.LocalMass

/-! # Restriction of dimensions at a simple object and on its component

The normalization of the entire component is independent of the original
module category exactly when the internal end belongs to the subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Local
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 4096

attribute [local instance] ClosedSimpleClasses.fusionCategory
open scoped CatLib.SerreSubcategory
variable {C M : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)]
    [Fintype (SimpleClass C)] (E : ClosedSimpleClasses ℂ C)
    {d : M → ℝ} (hd : IsModuleFPDimension (C := C) ℂ d)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ Y : M, IsFiniteSemisimple Y)
    (norm : (∑ i : SimpleClass M, d i.rep ^ 2) = fusionGlobalFPDim (C := C) ℂ)

omit [Linear ℂ M] [FiniteAbelianCategory ℂ M] [LinearModuleCategory C M ℂ]
    [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)] [Fintype (SimpleClass C)] in
theorem simple_pos {K : M} [Simple K] (h : IsModuleFPDimension (C := C) ℂ d)
    (s : IsFiniteSemisimple K) : 0 < d K := by
  rw [← h.iso (SimpleClass.repOfIso K) s]
  exact h.simple_pos _

include hd ss in
omit [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)] in
theorem restricted_vector (J : M) [Simple J] :
    let := RestrictAction.action E.property.ι M
    let := restriction_linear (M := M) E
    let P := orbit E.Category J
    let := fullSubcategoryAction P (stable E.Category J)
    IsModuleFPDimension (C := E.Category) ℂ (fun K : P.FullSubcategory => d K.obj) := by
  let := RestrictAction.action E.property.ι M
  let := restriction_linear (M := M) E
  let P := orbit E.Category J
  let := fullSubcategoryAction P (stable E.Category J)
  have simple := (orbitStructure E.Category ss J).2.2
  exact {
    simple_pos i := by
      let := simple i.rep
      exact simple_pos hd (ss _)
    sum e := hd.sum (P.ι.mapIso e ≪≫ P.ι.mapBiproduct _)
    action X K := by
      rw [E.fpDim_obj]
      exact hd.action X.obj K.obj }

include ss in
omit [Fintype (SimpleClass M)] [Nonempty (SimpleClass M)] in
/-- Equation (10.1) in v4, computed in the restricted component. -/
theorem restricted_end (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    let := RestrictAction.action E.property.ι M
    let := restriction_linear (M := M) E
    let P := orbit E.Category J
    let := fullSubcategoryAction P (stable E.Category J)
    ∀ [Fintype (SimpleClass P.FullSubcategory)] (t : P.FullSubcategory → ℝ),
      IsModuleFPDimension (C := E.Category) ℂ t → mass t = E.fpDim →
        fusionFPDim ℂ (E.supportedPart H).obj = t (base E.Category J) ^ 2 := by
  intro act lin P actP _ t ht nt
  let := (stable E.Category J).linearModuleCategory ℂ
  obtain ⟨_,sem,_⟩ := orbitStructure E.Category ss J
  let : Nonempty (SimpleClass P.FullSubcategory) := ⟨SimpleClass.of (base E.Category J)⟩
  have ind := orbitIndecomposable E.Category ss J
  have new := internalEnd_fpDim ht ind sem nt (projectedHom E P (stable E.Category J)
    (J := base E.Category J) (K := base E.Category J) a)
  rw [E.fpDim_obj] at new
  exact new

include hd irr ss norm in
/-- Lemma 10.1 in v4. The normalized dimension at the chosen simple is
unchanged exactly when the acting subcategory contains its internal end. -/
theorem lemma10_1 (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    let := RestrictAction.action E.property.ι M
    let := restriction_linear (M := M) E
    let P := orbit E.Category J
    let := fullSubcategoryAction P (stable E.Category J)
    ∀ [Fintype (SimpleClass P.FullSubcategory)] (t : P.FullSubcategory → ℝ),
      IsModuleFPDimension (C := E.Category) ℂ t → mass t = E.fpDim →
        (generated H ≤ E ↔ t (base E.Category J) = d J) := by
  intro act lin P actP _ t ht nt
  have sem := (orbitStructure E.Category ss J).2.1
  rw [← (projected_dim E H).2, restricted_end E ss J a t ht nt,
    internalEnd_fpDim hd irr ss norm a, sq_eq_sq₀ (ht.nonneg (sem _)) (hd.nonneg (ss J))]

include hd irr ss norm in
/-- Proposition 10.1, for any normalized dimension t on the component.
The dimension formula holds even for nonsimple objects. -/
theorem proposition10_1 (J : M) [Simple J] {H : C} (a : ModuleInternalHom C J J H) :
    let := RestrictAction.action E.property.ι M
    let := restriction_linear (M := M) E
    let P := orbit E.Category J
    let := fullSubcategoryAction P (stable E.Category J)
    ∀ [Fintype (SimpleClass P.FullSubcategory)] (t : P.FullSubcategory → ℝ),
      IsModuleFPDimension (C := E.Category) ℂ t → mass t = E.fpDim →
        Comparison (fun K => d K.obj) t (base E.Category J) E.fpDim
          (fusionFPDim ℂ H) (fusionFPDim ℂ (E.supportedPart H).obj) (generated H ≤ E) := by
  intro act lin P actP _ t ht nt
  let := (stable E.Category J).linearModuleCategory ℂ
  obtain ⟨_,sem,simpObj⟩ := orbitStructure E.Category ss J
  let : Nonempty (SimpleClass P.FullSubcategory) := ⟨SimpleClass.of (base E.Category J)⟩
  have ind := orbitIndecomposable E.Category ss J
  have scale := (restricted_vector E hd ss J).proportional ht ind sem
  have old := internalEnd_fpDim hd irr ss norm a
  have new := restricted_end E ss J a t ht nt
  exact compare _ _ _ (fun K _ => by let := simpObj K; exact simple_pos hd (ss K.obj))
    scale nt old new (projected_dim E H).1 (projected_dim E H).2

end CatLib.Frobenius.Local
