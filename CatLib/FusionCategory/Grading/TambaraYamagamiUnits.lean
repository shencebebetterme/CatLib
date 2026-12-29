/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:49:43 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Modularization
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
public import CatLib.CategoryTheory.Monoidal.InvertibleClasses
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Invertible classes in dominant Tambara–Yamagami images -/

@[expose] public section
noncomputable section
namespace CatLib.HasTambaraYamagamiRules
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
open ClosedSimpleClasses
section
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
local notation "U" => (Skeleton C)ˣ
set_option backward.isDefEq.respectTransparency false
include k

/-- Invertible simple labels are exactly the units of the skeleton. -/
def _root_.CatLib.ClosedSimpleClasses.invertibleLabelsEquiv [Fintype (SimpleClass C)] :
    (invertibles k C).Label ≃ (U) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let f (i : (invertibles k C).Label) :=
    ((isTensorInvertible_iff_isUnit i.val.rep).mp i.property).unit
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j e
    have w : toSkeleton i.val.rep = toSkeleton j.val.rep := congrArg Units.val e
    exact Subtype.ext (SimpleClass.eq_of_nonempty_rep_iso (toSkeleton_eq_toSkeleton_iff.mp w))
  intro u
  let X := (fromSkeleton C).obj u.val
  have hx : toSkeleton X = u := toSkeleton_fromSkeleton_obj _
  have inv := (isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit)
  let := inv.simple
  refine ⟨⟨.of X,inv.of_iso (SimpleClass.repOfIso X).symm⟩,?_⟩
  exact Units.ext ((toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso X⟩).trans hx)

theorem pointed_dimension [Fintype (SimpleClass C)] :
    (invertibles k C).fpDim = (Nat.card (U) : ℝ) := by
  rw [fpDim_eq_card_of_invertible k _ (fun _ a => a),
    ← Nat.card_congr (invertibleLabelsEquiv k (C := C)),
    Nat.card_eq_fintype_card,Fintype.card_subtype]

end

variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [BraidedFusionCategory k C] [BraidedFusionCategory k D]
local notation "U" => (Skeleton C)ˣ
local notation "V" => (Skeleton D)ˣ
set_option backward.isDefEq.respectTransparency false

include k

variable (J : C ⥤ D) [J.Braided] [J.Additive] (dom : IsDominant J)
  (np : ¬ IsPointedTensorCategory (C := D))
local notation "φ" => Units.map (Skeleton.monoidHom J)
include dom

theorem unit_kernel (nd : IsMugerNondegenerate D) (g : U) :
    g ∈ (φ).ker ↔ ∀ Y, Centralizes ((fromSkeleton C).obj g.val) Y := by
  let X := (fromSkeleton C).obj g.val
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have inv := (isTensorInvertible_iff_isUnit X).mpr
    (by unfold X; rw [toSkeleton_fromSkeleton_obj]; exact g.isUnit)
  let := (inv.map J).simple
  rw [← Deequivariantization.kernel_iff_transparent J dom nd]
  have h : g ∈ (φ).ker ↔ Nonempty (J.obj X ≅ 𝟙_ D) := by
    rw [MonoidHom.mem_ker,← Units.val_inj]
    change toSkeleton (J.obj X) = (1 : Skeleton D) ↔ _
    rw [Skeleton.one_eq,toSkeleton_eq_toSkeleton_iff]
  rw [h]
  constructor
  · rintro ⟨e⟩
    rw [← nd]
    exact fun Y _ => ((Centralizes.unit_left Y).symm.of_mono_right e.hom).symm
  intro a
  let i := SimpleClass.of (J.obj X)
  obtain ⟨n,⟨e⟩⟩ := a
  have m := unitClass_of_isSumOfTensorUnits k i ⟨n,⟨SimpleClass.repOfIso (J.obj X) ≪≫ e⟩⟩
  exact SimpleClass.of_eq_iff.mp m

include np

theorem unit_surjective (h : HasGeneralizedTambaraYamagamiRules C) :
    Function.Surjective (φ) := by
  intro u
  let X := (fromSkeleton D).obj u.val
  have hx : toSkeleton X = u := toSkeleton_fromSkeleton_obj _
  have inv := (isTensorInvertible_iff_isUnit X).mpr (hx ▸ u.isUnit)
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let := inv.simple
  obtain ⟨i,r⟩ := TensorConstituents.surjective_of_dominant k J dom (SimpleClass.of X)
  have hi := (h.invertible_iff_of_occurs k J dom np r).mp (inv.of_iso (SimpleClass.repOfIso X).symm)
  obtain ⟨e⟩ := TensorConstituents.iso_of_invertible k J r hi
  refine ⟨((isTensorInvertible_iff_isUnit i.rep).mp hi).unit,Units.ext ?_⟩
  exact (toSkeleton_eq_toSkeleton_iff.mpr ⟨J.mapIso ((skeletonEquivalence C).counitIso.app i.rep) ≪≫
    e.symm ≪≫ SimpleClass.repOfIso X⟩).trans hx


variable [J.Faithful] [CharZero k] (nd : IsMugerNondegenerate D) (h : HasTambaraYamagamiRules C)
include h nd

theorem card_target_units : Nat.card (V) = 2 := by
  let := SimpleClass.fintype k D
  have ni := mt (h.integral_iff_pointed k J dom nd).mp np
  have dim := (h.ising_of_not_integral k J dom nd ni).1
  have g := h.of_dominant k J dom np
  rw [g.global_eq_twice_pointed k,pointed_dimension] at dim
  have eq : (Nat.card (V) : ℝ) = 2 := by linarith
  exact_mod_cast eq

/-- The group of invertibles is the quotient by the transparent invertibles. -/
def quotient_units : (U) ⧸ (φ).ker ≃* (V) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (unit_surjective k J dom np h.toHasGeneralizedTambaraYamagamiRules)

def target_units : (V) ≃* Multiplicative (ZMod 2) :=
  mulEquivOfPrimeCardEq (card_target_units k J dom np nd h)
    (by simp [Nat.card_eq_fintype_card,ZMod.card])

end CatLib.HasTambaraYamagamiRules
