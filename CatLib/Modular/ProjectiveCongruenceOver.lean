/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:25:03 +08:00
-/
module

public import CatLib.Modular.ProjectiveActionOver
public import CatLib.Modular.CongruenceGeneratorTest
public import CatLib.Modular.TwistPeriod
public import CatLib.Modular.Representation.Intertwining
import CatLib.TensorCategory.CongruenceKernel

/-! # Exact projective level over the ground field

The order of translation is the common period of the simple twists,
including in positive characteristic. In characteristic zero the action
descends to the finite modular group at exactly that level.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open CongruenceProjection hiding diagonal
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]
    (r : RibbonStructure C) (hm : r.IsModular k)
local notation "I" => SimpleClass C
local notation "t" => twistScalar k r

local notation "N" => ribbonTwistLevelOver k r

/-- Passing to PGL does not shorten the period because of the unit label. -/
theorem projectiveTranslationOrderOver :
    orderOf (ProjGenLinGroup.mk (ribbonTranslationGLOver k r)) = N := by
  rw [← orderOf_inv (ProjGenLinGroup.mk _), ← map_inv, ← orderOf_twistMatrix_over]
  exact (r.premodular k).orderOf_mk_eq_orderOf_twistMatrix k rfl

/-- The projective action with unnormalized Hopf links and inverse twists. -/
def ribbonProjectiveRepresentationOver : SL(2, ℤ) →* PGL(I,k) :=
  (exists_ribbonProjectiveRepresentation_over k r hm).choose

local notation "R" => ribbonProjectiveRepresentationOver k r hm

@[simp] theorem ribbonProjectiveRepresentationOver_S :
    R ModularGroup.S = ProjGenLinGroup.mk (isUnit_sMatrix_over k r hm).unit :=
  (exists_ribbonProjectiveRepresentation_over k r hm).choose_spec.1

@[simp] theorem ribbonProjectiveRepresentationOver_T :
    R ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGLOver k r) :=
  (exists_ribbonProjectiveRepresentation_over k r hm).choose_spec.2

theorem projectiveTranslationOrder : orderOf (R ModularGroup.T) = N := by
  rw [ribbonProjectiveRepresentationOver_T, projectiveTranslationOrderOver]

/-- The two conventions for the modular action differ by orientation reversal. -/
theorem ribbonProjectiveRepresentationOver_eq_reverse :
    R = (TensorCategory.modularRep k r.θ).comp modularReverse :=
  hm.eq_modularRep_comp_modularReverse k rfl rfl
    (ribbonProjectiveRepresentationOver_S k r hm) (ribbonProjectiveRepresentationOver_T k r hm)

/-- Any lifts of the prescribed generators yield the same projective action. -/
theorem ribbonProjectiveRepresentationOver_unique {A B : GL I k} (ha : A.val = r.sMatrix k)
    (hb : B.val = Matrix.diagonal (fun i : I => (t i)⁻¹))
    (ρ : SL(2, ℤ) →* PGL(I,k)) (hs : ρ ModularGroup.S = ProjGenLinGroup.mk A)
    (ht : ρ ModularGroup.T = ProjGenLinGroup.mk B) : ρ = R := by
  rw [ribbonProjectiveRepresentationOver_eq_reverse]
  exact hm.eq_modularRep_comp_modularReverse k ha hb hs ht

variable [CharZero k]

/-- The Ng–Schauenburg level criterion in the inverse-twist convention. -/
theorem ribbon_projective_gamma_le_ker_iff_over (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (R).ker ↔ N ∣ m := by
  constructor
  · rw [← projectiveTranslationOrder k r hm]
    exact ModularGroup.orderOf_map_T_dvd_of_Gamma_le_ker R
  · intro hn
    rw [ribbonProjectiveRepresentationOver_eq_reverse]
    rw [← orderOf_twistMatrix_over k r] at hn
    exact fun _ hg => hm.Gamma_le_ker_modularRep k
      (modularReverse_mem_Gamma (gamma_le_of_dvd hn hg))

/-- One can test the entire principal subgroup just on the simple twists. -/
theorem ribbon_projective_gamma_le_ker_iff_twists (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (R).ker ↔ ∀ i, t i ^ m = 1 :=
  (ribbon_projective_gamma_le_ker_iff_over k r hm m).trans (ribbonTwistLevelOver_dvd_iff k r m)

/-- The kernel is a congruence subgroup and the image is bounded by the
size of the finite modular group at its exact level. -/
theorem ribbon_projective_range_finite_over :
    CongruenceSubgroup.IsCongruenceSubgroup (R).ker ∧ Finite (R).range ∧
      Nat.card (R).range ≤ Nat.card SL(2, ZMod N) := by
  have h := (ribbon_projective_gamma_le_ker_iff_over k r hm N).mpr dvd_rfl
  exact ⟨⟨N, NeZero.ne _, h⟩, range_card_le_of_gamma_le_ker R h⟩

/-- A finite quotient action with prescribed values on the two generators. -/
theorem exists_ribbon_projective_congruence_over :
    ∃ ψ : SL(2, ZMod N) →* PGL(I,k),
      ψ (inversion (ZMod N)) = ProjGenLinGroup.mk (isUnit_sMatrix_over k r hm).unit ∧
      ψ (upper 1) = ProjGenLinGroup.mk (ribbonTranslationGLOver k r) ∧
      ∀ g, ψ (reduction N g) = R g := by
  obtain ⟨ψ, eq⟩ := exists_congruence_descent R
    ((ribbon_projective_gamma_le_ker_iff_over k r hm N).mpr dvd_rfl)
  exact ⟨ψ, by rw [← reduction_inversion, eq, ribbonProjectiveRepresentationOver_S],
    by rw [← reduction_translation, eq, ribbonProjectiveRepresentationOver_T], eq⟩

end CatLib.FusionCenter
