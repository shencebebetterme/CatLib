/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:25:03 +08:00
-/
module

public import CatLib.Modular.ProjectiveActionOver
public import CatLib.Modular.CongruenceGeneratorTest
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
import CatLib.QuantumTopology.Congruence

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

/-- Least common multiple of the orders of the simple twists. -/
def ribbonTwistLevelOver : ℕ := Finset.univ.lcm fun i : I => orderOf (t i)
local notation "N" => ribbonTwistLevelOver k r

theorem ribbonTwistLevelOver_pos : 0 < N :=
  Nat.pos_of_ne_zero <| Finset.lcm_ne_zero_iff.mpr fun i _ =>
    (twistScalar_isOfFinOrder k r i (Vafa.simpleTwist_isOfFinOrder k r i)).orderOf_pos.ne'

instance : NeZero N := ⟨(ribbonTwistLevelOver_pos k r).ne'⟩

theorem ribbonTwistLevelOver_dvd_iff (n : ℕ) :
    N ∣ n ↔ ∀ i, t i ^ n = 1 := by
  constructor
  · intro h i
    exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_lcm (Finset.mem_univ i)).trans h)
  · intro h
    exact Finset.lcm_dvd fun i _ => orderOf_dvd_iff_pow_eq_one.mpr (h i)

theorem orderOf_twistMatrix_over : orderOf (diagonal t) = N := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, diagonal_pow, ← diagonal_one]
    exact congrArg diagonal (funext ((ribbonTwistLevelOver_dvd_iff k r N).mp dvd_rfl))
  · rw [ribbonTwistLevelOver_dvd_iff]
    have h := pow_orderOf_eq_one (diagonal t)
    rw [diagonal_pow, ← diagonal_one, diagonal_injective.eq_iff] at h
    exact fun i => congrFun h i

/-- Passing to PGL does not shorten the period because of the unit label. -/
theorem projectiveTranslationOrderOver :
    orderOf (ProjGenLinGroup.mk (ribbonTranslationGLOver k r)) = N := by
  let := BraidedFusionCategory.ofExisting k C
  rw [← orderOf_twistMatrix_over, ← orderOf_inv (ProjGenLinGroup.mk _), ← map_inv]
  exact QuantumTopology.projectiveTwistOrder k r rfl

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

variable [CharZero k]

/-- The Ng–Schauenburg level criterion in the inverse-twist convention. -/
theorem ribbon_projective_gamma_le_ker_iff_over (m : ℕ) :
    CongruenceSubgroup.Gamma m ≤ (R).ker ↔ N ∣ m := by
  let := BraidedFusionCategory.ofExisting k C
  rw [← orderOf_twistMatrix_over]
  exact QuantumTopology.projectiveCongruence k r hm rfl rfl R
    (ribbonProjectiveRepresentationOver_S k r hm) (ribbonProjectiveRepresentationOver_T k r hm) m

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
