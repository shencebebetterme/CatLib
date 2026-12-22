/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 13:11:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DimensionFields
public import CatLib.FusionCategory.Grading.PointedRadical
public import CatLib.FusionCategory.SuperWitt.PrimePowerDescent

/-! # Triviality of the dimensional grading in the absence of symmetric obstructions

Gannon–Schopieray, Propositions 3.10 and 3.12. The centralizer of the neutral
component is contained in the pointed radical. This avoids a decomposition
into simple factors over super vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter IntermediateField ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C
local notation "K₀" => ℚ⟮(fusionGlobalFPDim (C := C) k : ℂ)⟯
local notation "D" => dimensionSubcategory (C := C) k (K₀)
local notation "P" => invertibles k C
set_option quotPrecheck false
local notation "Z" => (⊤ : ClosedSimpleClasses k C).centralizer

theorem pointed_le_dimension (K : IntermediateField ℚ ℂ) :
    (P) ≤ dimensionSubcategory k K := by
  intro i h
  apply ((dimensionSubcategory k K).simple_rep i).mp
  rw [dimensionSubcategory_iff,fusionFPDim_rep_of_invertible k i h,Complex.ofReal_one]
  exact K.one_mem

theorem adjoint_mem_dimension (i : SimpleClass C) :
    (D).property (i.rep ⊗ (i.repᘁ : C)) := by
  rw [dimensionSubcategory_iff,fusionFPDim_tensor,fusionFPDim_dual_rep,← sq,
    Complex.ofReal_pow,fusionGlobalFPDim_eq_basedRing,fusionFPDim_eq_basedRing,fusionObjectClass_rep]
  exact (fusionBasedRingData k).fpDim_sq_mem_globalFPField (fusionBasedRingData_isFusion k).2 _

theorem dimension_centralizer_radical
    (inv : ∀ Y : C, Simple Y → (∀ V, Centralizes (Y ⊗ (Yᘁ : C)) V) → IsTensorInvertible Y) :
    (D).centralizer ≤ (P) ⊓ (P).centralizer := by
  refine le_inf ?_ (centralizer_antitone (pointed_le_dimension _))
  intro i h
  apply inv i.rep inferInstance
  have e : braidedCentralizer (⊤ : Sub).property (i.rep ⊗ (i.repᘁ : C)) := by
    apply (braidedCentralizer_iff_simples _ _).mpr
    intro Y _ _
    let j := SimpleClass.of Y
    have t := projectivelyCentralizes_iff_centralizes_adjoint (k := k) i.rep j.rep
    have v := t.2.mp (t.1.mpr (h _ (adjoint_mem_dimension j)))
    exact v.of_mono_right (SimpleClass.repOfIso Y).inv
  exact fun V => e V (fun _ _ => trivial)

variable [CharZero k]

private theorem dimension_top (le : (D).centralizer ≤ P) (h : (D).centralizer ≤ Z) (X : C) :
    (fusionFPDim k X : ℂ) ∈ K₀ := by
  have e : (D).centralizer = Z := le_antisymm h (centralizer_antitone le_top)
  have c : (Z) ≤ D := by
    rw [← e]
    exact le.trans (pointed_le_dimension _)
  have top : (D) = ⊤ := by
    rw [← (D).doubleCentralizer_of_contains_center c,e]
    exact top_unique (le_centralizer_centralizer _)
  rw [← dimensionSubcategory_iff,top,property_top]
  trivial

/-- Proposition 3.10. -/
theorem SuperCenter.dimension_mem (s : SuperCenter k C)
    (no : ∀ T : Sub, T.Tannakian → T = ⊥) (X : C) :
    (fusionFPDim k X : ℂ) ∈ K₀ := by
  have l := dimension_centralizer_radical (k := k) (C := C)
    (fun Y _ => s.invertible_of_transparent_adjoint Y)
  have b := (strictMono_fpDim.monotone l).trans (radical_bound (fun T _ => no T))
  have v : (Z) = FusionImage.classes k s.F s.ff := by
    apply SetLike.ext
    intro i
    change braidedCentralizer (⊤ : Sub).property i.rep ↔ s.F.essImage i.rep
    rw [s.transparent]
    exact ⟨fun h V => h _ (fun _ _ => trivial), fun h V _ => h V⟩
  have := SimpleClass.fintype k (SVec k)
  have d : (Z).fpDim = 2 := by rw [v,FusionImage.fpDim,SVec.globalFPDim]
  refine dimension_top (l.trans inf_le_left) ?_ X
  exact le_of_eq ((centralizer_antitone (show (D) ≤ ⊤ from le_top)).eq_or_lt.resolve_right
    (fun lt => (not_lt_of_ge (b.trans d.ge)) (strictMono_fpDim lt))).symm

/-- Proposition 3.12. -/
theorem dimension_mem_of_no_symmetric (nd : IsMugerNondegenerate C)
    (no : ∀ T : Sub, T ≤ T.centralizer → T = ⊥) (X : C) :
    (fusionFPDim k X : ℂ) ∈ K₀ := by
  have l := dimension_centralizer_radical (k := k) (C := C) (fun Y _ h =>
    (tensor_dual_trivial_iff_invertible (k := k) Y).mp (by rw [← show braidedCentralizer (⊤ : ObjectProperty C) = _ from nd]; exact fun V _ => h V))
  rw [no _ pointed_radical_symmetric] at l
  exact dimension_top (l.trans bot_le) (l.trans bot_le) X

end CatLib