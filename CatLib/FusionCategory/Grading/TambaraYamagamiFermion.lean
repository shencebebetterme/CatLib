/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:25:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TambaraYamagamiDimension
public import CatLib.FusionCategory.Witt.Fermion
public import CatLib.FusionCategory.Witt.Positive
public import CatLib.FusionCategory.Dimension.IntegralSimpleRibbon

/-! # The fermion of a nondegenerate generalized Tambara–Yamagami category

The unique nontrivial adjoint simple centralizes every invertible and
fixes every noninvertible simple. If its self-braiding were trivial, the
positive ribbon would force transparency. See Natale, arXiv:1110.1686,
Lemma 5.4(i).
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Limits
open scoped Classical
namespace CatLib
open FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

namespace HasGeneralizedTambaraYamagamiRules
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (h : HasGeneralizedTambaraYamagamiRules C)
local notation "γ" => fusionUniversalGrading k C
local notation "P" => ClosedSimpleClasses.invertibles k C
local notation "u₀" => fusionUnitClass (C := C) k

include h

/-- The universal neutral component consists of invertibles. -/
theorem invertible_of_neutral {g : SimpleClass C} (hg : (γ).degree g = 1) :
    IsTensorInvertible g.rep := by
  have le := h.adjoint_le_pointed k
  rw [← ClosedSimpleClasses.invertibles_property k C, ← fusionUniversalGrading_neutral k C] at le
  exact ((P).simple_rep g).mp (le _ (((γ).component_simple_rep _ _).mpr hg))

/-- Generalized Tambara–Yamagami categories are weakly integral. -/
theorem weaklyIntegral : IsWeaklyIntegralFusion (C := C) k := by
  refine ⟨2 * ((Finset.univ.filter (P).mem).card : ℤ), ?_⟩
  rw [h.global_eq_twice_pointed k, ClosedSimpleClasses.fpDim_eq_card_of_invertible k (P)
    (fun _ hg => hg)]
  push_cast
  rfl

/-- The adjoint component has precisely two simples, the unit and an
invertible object of order two. -/
theorem neutral_pair [CharZero k] [BraidedCategory C] (nd : IsMugerNondegenerate C) :
    ∃ g : SimpleClass C, g ≠ u₀ ∧ Nonempty (g.rep ⊗ g.rep ≅ 𝟙_ C) ∧
      ∀ j, (γ).degree j = 1 ↔ j = u₀ ∨ j = g := by
  let S := (γ).neutralClasses
  have card : (Finset.univ.filter S.mem).card = 2 := by
    have e := (ClosedSimpleClasses.fpDim_eq_card_of_invertible k S
      (fun _ hj => h.invertible_of_neutral k hj)).symm.trans (h.neutral_fpDim_two k nd)
    exact_mod_cast e
  obtain ⟨a, b, ne, pair⟩ := Finset.card_eq_two.mp card
  have mem (j : SimpleClass C) : (γ).degree j = 1 ↔ j = a ∨ j = b := by
    change S.mem j ↔ _
    have e := Finset.ext_iff.mp pair j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using e
  obtain ⟨g, ng, all⟩ : ∃ g, g ≠ u₀ ∧ ∀ j, (γ).degree j = 1 ↔ j = u₀ ∨ j = g := by
    rcases (mem u₀).mp (γ).degree_unit with rfl | rfl
    · exact ⟨b, ne.symm, mem⟩
    · exact ⟨a, ne, fun j => (mem j).trans or_comm⟩
  refine ⟨g, ng, ?_, all⟩
  let B := fusionBasedRingData (C := C) k
  have hg := (all g).mpr (Or.inr rfl)
  have du : B.dual u₀ = u₀ := by
    apply B.basis.injective
    have hu : B.basis u₀ = 1 := fusionClassBasis_unit k
    rw [← B.anti_basis, hu, map_one, MulOpposite.unop_one]
  have dg : B.dual g = g :=
    ((all (B.dual g)).mp (S.dual g hg)).resolve_left
      (fun e => ng (B.dual.injective (e.trans du.symm)))
  let := simple_rightDual k g.rep
  let e : g.repᘁ ≅ g.rep := (SimpleClass.repOfIso (g.repᘁ : C)).symm ≪≫
    eqToIso (congrArg SimpleClass.rep dg)
  let := ((h.invertible_of_neutral k hg).pairing_isIso (g.repᘁ : C)).2
  exact ⟨whiskerLeftIso g.rep e.symm ≪≫ (asIso (η_ g.rep (g.repᘁ : C))).symm⟩

end HasGeneralizedTambaraYamagamiRules

section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]

include k in
/-- A trivial-twist simple centralizes every simple it fixes. -/
theorem centralizes_of_twist_one_of_fixes_over (r : RibbonStructure C) {g i : SimpleClass C}
    (t : r.θ.hom.app g.rep = 𝟙 _) (e : g.rep ⊗ i.rep ≅ i.rep) :
    Centralizes g.rep i.rep := by
  have eq : r.θ.hom.app (g.rep ⊗ i.rep) = twistScalar k r i • 𝟙 _ := by
    apply (cancel_mono e.hom).mp
    erw [← show e.hom ≫ r.θ.hom.app i.rep =
        r.θ.hom.app (g.rep ⊗ i.rep) ≫ e.hom from r.θ.hom.naturality e.hom,
      ← twistScalar_smul_id k r i, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id]
  have ht : r.θ.hom.app (g.rep ⊗ i.rep) = r.θ.hom.app g.rep ⊗ₘ r.θ.hom.app i.rep := by
    rw [eq, t, ← twistScalar_smul_id k r i]
    simp [MonoidalCategory.tensorHom_def, Linear.comp_smul]
  apply (cancel_mono (r.θ.hom.app g.rep ⊗ₘ r.θ.hom.app i.rep)).mp
  rw [← r.tensor, ht, Category.id_comp]

namespace HasGeneralizedTambaraYamagamiRules
variable [CharZero k] [Fintype (SimpleClass C)] (h : HasGeneralizedTambaraYamagamiRules C)
local notation "δ" => fusionUniversalGrading k C
include h

/-- If the invertibles have ribbon dimension one, the nonidentity neutral simple is a fermion.
Its self-braiding is minus the identity. -/
theorem neutral_fermion_of_ribbon (nd : IsMugerNondegenerate C) (r : RibbonStructure C)
    (one : ∀ i : SimpleClass C, IsTensorInvertible i.rep → ribbonTrace k r i.rep (𝟙 _) = 1) :
    ∃ g : SimpleClass C, IsFermion g.rep ∧
      ∀ j, (δ).degree j = 1 ↔ j = fusionUnitClass k ∨ j = g := by
  obtain ⟨g, ng, square, pair⟩ := h.neutral_pair k nd
  have hg := (pair g).mpr (Or.inr rfl)
  have inv := h.invertible_of_neutral k hg
  have cent : braidedCentralizer (pointedSubcategory (D := C)) g.rep := by
    rw [(adjoint_pointed_centralizers (k := k) nd).2, ← fusionUniversalGrading_neutral k C]
    exact ((δ).component_simple_rep _ _).mpr hg
  have nt : twistScalar k r g ≠ 1 := by
    intro ht
    apply ng
    apply (isMugerNondegenerate_iff k).mp nd
    intro i
    by_cases hi : IsTensorInvertible i.rep
    · exact cent _ (fun Q _ _ inc => inc _ hi)
    · obtain ⟨_, ⟨e⟩⟩ := (h.degree_one_iff_stabilizer k hi g).mp hg
      exact centralizes_of_twist_one_of_fixes_over k r
        (by rw [← twistScalar_smul_id k r g, ht, one_smul]; rfl) e
  have cross := RibbonStructure.self_braiding_of_dimension_one k r g inv (one g inv)
  have c : (β_ g.rep g.rep).hom ≫ (β_ g.rep g.rep).hom = 𝟙 _ :=
    cent _ (fun Q _ _ inc => inc _ inv)
  let := inv.isEquivalence_tensorLeft
  let : Simple (g.rep ⊗ g.rep) := simple_obj (tensorLeft g.rep) g.rep
  rw [cross, Linear.smul_comp, Category.id_comp, smul_smul, ← sq] at c
  have sqt : twistScalar k r g ^ 2 = 1 :=
    smul_left_injective k (id_nonzero (g.rep ⊗ g.rep)) (c.trans (one_smul k _).symm)
  have neg := (sq_eq_one_iff.mp sqt).resolve_left nt
  exact ⟨g, ⟨square, by rw [cross, neg, neg_one_smul]⟩, pair⟩

end HasGeneralizedTambaraYamagamiRules
end

/-- Natale 5.4(i) over an algebraically closed field of characteristic zero. -/
theorem HasGeneralizedTambaraYamagamiRules.exists_neutral_fermion_over
    (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {C : Type 1}
    [Category.{0} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C) (nd : IsMugerNondegenerate C) :
    ∃ g : SimpleClass C, IsFermion g.rep ∧
      ∀ j, (fusionUniversalGrading k C).degree j = 1 ↔ j = fusionUnitClass k ∨ j = g := by
  obtain ⟨r,hr⟩ := (h.weaklyIntegral k).ribbon_integral_simples
  refine h.neutral_fermion_of_ribbon k nd r ?_
  intro i inv
  simpa only [Nat.cast_one] using hr i 1 (by rw [fusionFPDim_rep_of_invertible k i inv,Nat.cast_one])

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A trivial-twist simple centralizes every simple it fixes. -/
theorem centralizes_of_twist_one_of_fixes (r : RibbonStructure C) {g i : SimpleClass C}
    (t : r.θ.hom.app g.rep = 𝟙 _) (e : g.rep ⊗ i.rep ≅ i.rep) :
    Centralizes g.rep i.rep := by
  exact centralizes_of_twist_one_of_fixes_over ℂ r t e

namespace HasGeneralizedTambaraYamagamiRules
variable [Fintype (SimpleClass C)] (h : HasGeneralizedTambaraYamagamiRules C)
local notation "δ" => fusionUniversalGrading ℂ C
include h

/-- Over the complex numbers the nonidentity neutral simple is a fermion.
Its self-braiding is minus the identity. -/
theorem exists_neutral_fermion (nd : IsMugerNondegenerate C) :
    ∃ g : SimpleClass C, IsFermion g.rep ∧
      ∀ j, (δ).degree j = 1 ↔ j = fusionUnitClass ℂ ∨ j = g := by
  obtain ⟨r, pos⟩ := pseudoUnitary_iff_positiveRibbon.mp
    (IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral (h.weaklyIntegral ℂ))
  refine h.neutral_fermion_of_ribbon ℂ nd r ?_
  intro i inv
  rw [ribbonTrace_id_eq_ribbonSimpleDimension]
  exact (pos i).trans (by rw [fusionFPDim_rep_of_invertible ℂ i inv, Complex.ofReal_one])

end HasGeneralizedTambaraYamagamiRules
end CatLib
