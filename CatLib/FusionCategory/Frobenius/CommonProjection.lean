/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:14:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwoSidedOrbit
public import CatLib.FusionCategory.Frobenius.SmallComponents

/-! # Comparing component masses when the projected end is unchanged -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwoSided
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter DeligneTensorProduct InternalHochschild Local
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] FusionCategory.reverseTensor fusionProductCategory
  ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 4096

open scoped CatLib.Frobenius.TwoSided
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local notation "Q" => FusionProduct ℂ C Cᴹᵒᵖ
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ
local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

open Linking TwoCategory TwoCategory.ModCat LocalBlock

section
variable {R : Type 1} [Category.{0} R] [FusionCategory ℂ R] [Fintype (SimpleClass R)]
    {D E : ClosedSimpleClasses ℂ R} {N : Modules R} {J : N} {H : R}

def descend (P : Induction E N J H) (le : D ≤ E)
    (supp : D.property (E.supportedPart H).obj) : Induction D N J H := by
  let p := E.supportedPart H
  let q : SupportedPart D.property H :=
    { obj := p.obj
      supported := supp
      ι := p.ι
      factors := fun h f => p.factors (fun i hi => le (h i hi)) f }
  exact { P with projected := P.projected ≪≫ q.congr (D.supportedPart H) (Iso.refl _) }

variable [Fintype (SimpleClass N.carrier)] [Nonempty (SimpleClass N.carrier)]
    (irr : IsIndecomposableSemisimpleAction (C := R) (M := N.carrier))
    {d : N.carrier → ℝ} (hd : IsModuleFPDimension (C := R) ℂ d)
    (nd : mass d = fusionGlobalFPDim (C := R) ℂ)

include irr hd nd in
theorem common_factor [Simple J] (a : ModuleInternalHom R J J H)
    (P : Induction E N J H) (le : D ≤ E) (supp : D.property (E.supportedPart H).obj) :
    P.link.tgt.componentMass E J / E.categoricalDim = P.link.tgt.componentMass D J / D.categoricalDim ∧
      normalizedMass E N.semisimple d J = normalizedMass D N.semisimple d J := by
  let S := descend P le supp
  exact ⟨(P.proposition10_3 a).2.1.trans (S.proposition10_3 a).2.1.symm,
    (P.corollary10_4 a irr d hd nd).2.1.trans (S.corollary10_4 a irr d hd nd).2.1.symm⟩

end

variable [Fintype (SimpleClass C)] (D E : ClosedSimpleClasses ℂ C)
    (X : C) [Simple X]

omit [Fintype I] in
theorem fp_translate {d : C → ℝ} (hd : IsModuleFPDimension (C := Q) ℂ d) (i : I) :
    d i.rep = fusionFPDim ℂ i.rep * d (𝟙_ C) := by
  let e := act i.rep (𝟙_ C) (𝟙_ C) ≪≫ ρ_ _ ≪≫ ρ_ _
  have eq := hd.action (pair i.rep (𝟙_ C)) (𝟙_ C)
  refine ((hd.iso e (ss _)).symm.trans eq).trans ?_
  unfold pair
  rw [fusionProduct_objFPDim,fusionFPDim_reverse]
  change fusionFPDim ℂ i.rep * fusionFPDim ℂ (𝟙_ C) * _ = _
  rw [fusionFPDim_unit,mul_one]

theorem fp_component [Fintype (SimpleClass Q)] {d : C → ℝ}
    (hd : IsModuleFPDimension (C := Q) ℂ d) :
    normalizedMass (product D E) ss d X =
      fpMass (doubleCoset D E X) * d (𝟙_ C) ^ 2 / (D.fpDim * E.fpDim) := by
  let S := product D E
  let := RestrictAction.action S.property.ι C
  let := restriction_linear (M := C) S
  let P := orbit S.Category X
  obtain ⟨fin,_,underlying⟩ := orbitStructure S.Category ss X
  let := SimpleClass.fintype ℂ P.FullSubcategory
  have iff (i : I) : P i.rep ↔ i ∈ doubleCoset D E X := by
    rw [← orbit_iff D E,show P = orbit S.Category X from rfl,
      orbit_iff_retract S.Category ss X]
    exact ⟨fun ⟨U,r⟩ => ⟨U.obj,U.property,r⟩,fun ⟨U,h,r⟩ => ⟨⟨U,h⟩,r⟩⟩
  change mass (fun K : P.FullSubcategory => d K.obj) / (product D E).fpDim = _
  rw [sum_supported P underlying (fun e => hd.iso e (ss _)),product_fp,fpMass,Finset.sum_mul]
  simp_rw [iff,fp_translate hd,mul_pow]
  rw [← Finset.sum_filter]
  simp

theorem one_sided (h : D.property (X ⊗ (Xᘁ : C))) :
    categoricalMass (component D X) = D.categoricalDim ∧
      fpMass (component D X) = D.fpDim := by
  let := regularLinearModuleCategory (C := C) ℂ
  let : Nonempty I := ⟨SimpleClass.of X⟩
  have eq : fpMass (component D X) / D.fpDim = 1 := by
    rw [regular_normalized]
    exact (normalizedMass_formula D (regular_vector C) (regular_ind C) ss
      (fusionGlobalFPDim_numbering ℂ (Equiv.refl I)).symm X (ModuleInternalHom.regular X X)).2.mpr h
  obtain ⟨σ,e⟩ := regular_component_small D X (by rw [eq]; norm_num)
  rw [eq, Complex.ofReal_one, map_eq_one_iff σ σ.injective] at e
  exact ⟨(div_eq_one_iff_eq (nonzero D)).mp e,(div_eq_one_iff_eq D.fpDim_pos.ne').mp eq⟩

end CatLib.Frobenius.TwoSided
