/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:32:45 +08:00
-/
module

public import CatLib.Modular.Transitive.FermionCenter
public import CatLib.Modular.Transitive.Factors
public import CatLib.Modular.Transitive.Row
public import CatLib.FusionCategory.Dimension.NondegenerateCentralizer
public import CatLib.Modular.PositiveTwist
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # The two-element subcategory of a self-dual line -/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "Sub" => ClosedSimpleClasses ℂ C
variable {r : RibbonStructure C} {f : SimpleClass C}

structure LinePair (f : SimpleClass C) : Prop where
  different : f ≠ u
  dual : fusionDualClass ℂ f = f
  fp : fusionFPDim ℂ f.rep = 1

namespace LinePair

variable (h : LinePair f)
include h

theorem square : Nonempty (f.rep ⊗ f.rep ≅ 𝟙_ C) := by
  have i : IsTensorInvertible f.rep := (simple_invertible_iff_fpDim_sq_one ℂ _).mpr
    (by rw [h.fp,one_pow])
  let := simple_rightDual ℂ f.rep
  have e : f.rep ≅ f.repᘁ := eqToIso (congrArg SimpleClass.rep h.dual.symm) ≪≫
    SimpleClass.repOfIso _
  have := (i.pairing_isIso (f.repᘁ : C)).1
  exact ⟨whiskerRightIso e f.rep ≪≫ asIso (ε_ f.rep (f.repᘁ : C))⟩

def classes : Sub where
  mem i := i = u ∨ i = f
  unit := .inl rfl
  dual i m := by
    rcases m with rfl|rfl
    · exact .inl ((trivial (C:=C) ℂ).dual _ (trivial (C:=C) ℂ).unit)
    exact .inr h.dual
  mul i j l a b p := by
    obtain ⟨k,e,r⟩ : ∃ k : L, Nonempty (i.rep ⊗ j.rep ≅ k.rep) ∧ (k = u ∨ k = f) := by
      rcases a with rfl|rfl
      · exact ⟨j,⟨whiskerRightIso (fusionUnitClassRepIso ℂ) j.rep ≪≫ λ_ _⟩,b⟩
      rcases b with rfl|rfl
      · exact ⟨_,⟨whiskerLeftIso i.rep (fusionUnitClassRepIso ℂ) ≪≫ ρ_ _⟩,.inr rfl⟩
      exact ⟨_,⟨h.square.some ≪≫ (fusionUnitClassRepIso ℂ).symm⟩,.inl rfl⟩
    obtain ⟨g,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero p)
    have nz : g ≫ e.some.hom ≠ 0 := fun t => n ((cancel_mono e.some.hom).mp
      (t.trans Limits.zero_comp.symm))
    have := isIso_of_hom_simple nz
    have eq : l = k := by
      simpa only [SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨asIso (g ≫ e.some.hom)⟩
    exact eq.symm ▸ r

theorem mem (i : L) : i ∈ h.classes.centralizer ↔ Centralizes i.rep f.rep := by
  constructor
  · exact fun t => t f.rep ((h.classes.simple_rep f).mpr (.inr rfl))
  intro t X hX
  obtain ⟨n,v,⟨e⟩⟩ := exists_rep_decomposition ℂ X
  apply Centralizes.of_mono_right _ e.hom
  apply Centralizes.biproduct_right
  intro j
  have ne : Limits.biproduct.ι (fun a => (v a).rep) j ≠ 0 := by
    intro z
    apply id_nonzero (v j).rep
    rw [← Limits.biproduct.ι_π_self (fun a => (v a).rep) j,z,Limits.zero_comp]
  have w : v j ∈ h.classes := hX _ ⟨_,show Limits.biproduct.ι (fun a => (v a).rep) j ≫ e.inv ≠ 0 from
    fun z => ne ((cancel_mono e.inv).mp (z.trans Limits.zero_comp.symm))⟩
  change v j = u ∨ v j = f at w
  rcases w with w|w
  · rw [w]
    exact (Centralizes.unit_left i.rep).symm.of_mono_right (fusionUnitClassRepIso ℂ).hom
  rwa [w]

variable [Fintype (SimpleClass C)]

theorem size : h.classes.fpDim = 2 := by
  have eq : Finset.univ.filter h.classes.mem = {u,f} := by
    ext i
    rw [Finset.mem_filter,and_iff_right (Finset.mem_univ i),Finset.mem_insert,Finset.mem_singleton]
    rfl
  rw [fpDim_eq_sum,eq,Finset.sum_pair h.different.symm,fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),
    fusionFPDim_unit,h.fp]
  norm_num

theorem half (nd : IsMugerNondegenerate C) :
    2 * fusionGlobalFPDim (C:=h.classes.centralizer.Category) ℂ = fusionGlobalFPDim (C:=C) ℂ := by
  have e := h.classes.fpDim_mul_centralizer_of_ambient_nondegenerate nd
  rw [h.size] at e
  exact e

end LinePair
end CatLib.Fermionic
