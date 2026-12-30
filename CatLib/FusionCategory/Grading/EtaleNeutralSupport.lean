/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:36:58 +08:00
-/
module

public import CatLib.FusionCategory.Grading.EtaleDegreeIndex
public import CatLib.FusionCategory.Pointed.EtaleSupport
public import CatLib.TensorCategory.Crossed.Support

/-! # Graded étale algebras and invertible support

If the neutral simples are exactly the invertibles, the two supports
recover the entire dimension of a connected étale algebra. The support
in the grading group measures the index of its invertible part.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsConnectedEtaleAlgebraObject
open CategoryTheory Limits MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    {G : Type*} [Group G] {A : C} [MonObj A]
    (ha : IsConnectedEtaleAlgebraObject k A) (γ : FusionGrading k C G)

/-- Equality in the support bound forces every simple summand to be invertible. -/
theorem pointed_of_degreeSupport_card_eq
    (h : (Nat.card (ha.degreeSupport γ) : ℝ) = fusionFPDim k A) : pointedSubcategory A := by
  rw [← ClosedSimpleClasses.invertibles_property k C]
  intro i occ
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have hi := (ha.invertible_homogeneousPart_iff γ _
    ((ha.mem_degreeSupport γ _).mpr ⟨i,occ,rfl⟩)).mpr h
  let := hi.simple
  obtain ⟨f,hf⟩ := occ
  obtain ⟨g,e⟩ := (γ.homogeneousPart (γ.degree i) A).factors
    ((γ.component_simple_rep _ i).mpr rfl) f
  have nz : g ≠ 0 := fun z => hf (by rw [← e,z,zero_comp])
  let := isIso_of_hom_simple nz
  exact hi.of_iso (asIso g).symm

variable (e : γ.neutralClasses = ClosedSimpleClasses.invertibles k C)
include e

theorem degreeSupport_eq_bot_iff_pointed :
    ha.degreeSupport γ = ⊥ ↔ pointedSubcategory A := by
  rw [ha.degreeSupport_eq_bot_iff γ]
  change γ.neutralClasses.property A ↔ _
  rw [e,ClosedSimpleClasses.invertibles_property]

theorem neutral_fpDim_eq_card_invertibleSupport :
    fusionFPDim k (γ.homogeneousPart 1 A).obj = Nat.card ha.invertibleSupport := by
  have p (i : SimpleClass C) : γ.degree i = 1 ↔ IsTensorInvertible i.rep := by
    change γ.neutralClasses.mem i ↔ _
    rw [e]
    rfl
  have q := ha.fpDim_eq_card_add
  rw [fusionFPDim_sum_simples, ← Fintype.sum_subtype_add_sum_subtype
    (fun i : SimpleClass C => IsTensorInvertible i.rep)] at q
  rw [γ.homogeneousPart_fpDim]
  simp_rw [p]
  rw [← Finset.sum_filter,Finset.sum_subtype _ (by
    simp : ∀ i : SimpleClass C, i ∈ Finset.univ.filter
      (fun j : SimpleClass C => IsTensorInvertible j.rep) ↔ IsTensorInvertible i.rep)]
  exact add_right_cancel q

theorem fpDim_eq_card_mul_invertibleSupport :
    fusionFPDim k A = Nat.card (ha.degreeSupport γ) * (Nat.card ha.invertibleSupport : ℝ) := by
  rw [ha.fpDim_eq_card_mul_neutral γ,ha.neutral_fpDim_eq_card_invertibleSupport γ e]

theorem fpDim_of_prime_neutral_invertibles (p : (Nat.card G).Prime)
    (odd : ¬ pointedSubcategory A) :
    fusionFPDim k A = Nat.card G * (Nat.card ha.invertibleSupport : ℝ) := by
  have h : ¬ γ.component k C 1 A :=
    (ha.degreeSupport_eq_bot_iff γ).not.mp ((ha.degreeSupport_eq_bot_iff_pointed γ e).not.mpr odd)
  rw [ha.fpDim_eq_card_mul_invertibleSupport γ e,ha.degreeSupport_eq_top_of_prime γ p h,
    Nat.card_congr Subgroup.topEquiv.toEquiv]

end CatLib.IsConnectedEtaleAlgebraObject
