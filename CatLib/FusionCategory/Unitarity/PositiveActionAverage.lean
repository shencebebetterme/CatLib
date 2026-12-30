/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:30:36 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Lifting.ActionTrace
public import CatLib.TensorCategory.Unitary.SimpleStandardSolution
public import CatLib.FusionCategory.Deformation.Weights
public import CatLib.CategoryTheory.Dagger.Polar.Compression
public import CatLib.CategoryTheory.Dagger.Polar.PositiveSum
public import CatLib.TensorCategory.Unitary.Action

/-! # Positive averages of endomorphisms of a module action

The reverse duality is the adjoint of a chosen right duality. Its right
trace supplies a strictly positive weight on each simple. No choice of a
pivotal structure or normalized dualities is needed. The partial trace
becomes a compression, so the sliding average preserves strict positivity.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalLeftAction
namespace CatLib.TensorCategory.Ocneanu

open CStarCategory Unitary.Modules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

/-- An averaging frame with positive weights and adjoint cups. -/
structure AveragingData.IsPositive (d : AveragingData ℂ C) : Prop where
  inhabited : Nonempty d.I
  simple : ∀ i, Simple (d.S i)
  cup : ∀ i, (d.pairing' i).coevaluation' = dagger (d.pairing i).evaluation'
  weight : ∀ i, ∃ a : ℝ, 0 < a ∧ d.w i = (a : ℂ)

/-- The positive average exists in every unitary fusion category. -/
theorem exists_positive_averagingData (C : Type*) [Category* C] [UnitaryFusionCategory C] :
    ∃ d : AveragingData ℂ C, d.IsPositive := by
  let := AdmitsFusion.ofExisting ℂ C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  obtain ⟨d, hs, hd⟩ := exists_averagingData_simple ℂ (C := C)
  obtain ⟨o, _⟩ := hd _ ‹Simple (𝟙_ C)›
  have hw : ∀ i, ∃ a : ℝ, 0 < a ∧
      (d.pairing i).coevaluation' ≫ dagger (d.pairing i).coevaluation' = (a : ℂ) • 𝟙 (𝟙_ C) := by
    intro i
    let := hs i
    exact UnitaryFusionCategory.positive_length_sq _
      (@exactPairing_maps_ne_zero C _ _ _ _ _ _ (d.pairing i) (id_nonzero (d.S i))).1
  choose a ha e using hw
  refine ⟨{ d with
      pairing' := fun i => DualitySolution.adjoint (d.pairing i)
      w := fun i => (a i : ℂ)
      link := ?_ }, ⟨o⟩, hs, fun i => rfl, fun i => ⟨_, ha i, rfl⟩⟩
  intro i j X f hf s t hst
  simp only [Pivotal.rightTrace, id_whiskerRight, Category.id_comp] at hst
  apply smul_left_injective ℂ (id_nonzero (𝟙_ C))
  dsimp
  rw [mul_comm, mul_smul, ← e i, mul_comm _ t, mul_smul, ← e j]
  exact hst

/-- Every nonzero map out of the tensor unit admits a retraction constructed
by scaling its own adjoint. -/
theorem unit_splitMono_of_ne_zero {X : C} (f : 𝟙_ C ⟶ X) (hf : f ≠ 0) : IsSplitMono f := by
  obtain ⟨a, ha, e⟩ := UnitaryFusionCategory.positive_length_sq f hf
  refine IsSplitMono.mk' ⟨(a : ℂ)⁻¹ • dagger f, ?_⟩
  rw [Linear.comp_smul, e, inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr ha.ne')]

end CatLib.TensorCategory.Ocneanu

namespace CatLib.TensorCategory.Ocneanu.AveragingData
open CStarCategory Unitary.Modules
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
variable {N : Type*} [Category* N] [Preadditive N] [Linear ℂ N] [CStarCategory N]
  [MonoidalLeftAction C N] [DaggerAction C N]
variable {d : AveragingData ℂ C} (hd : d.IsPositive)
attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

include hd in
/-- Positive weights preserve positivity of each compression. If the input
is invertible, the weighted compression is also a monomorphism. -/
theorem IsPositive.weighted_ptrace (i : d.I) {m : N}
    (p : d.S i ⊙ₗ m ⟶ d.S i ⊙ₗ m) (hp : Positive p) :
    Positive (d.w i • ActionTrace.ptrace (d.S i) (d.S' i) p) ∧
    (IsIso p → Mono (d.w i • ActionTrace.ptrace (d.S i) (d.S' i) p)) := by
  have cup : η_ (d.S' i) (d.S i) = dagger (ε_ (d.S i) (d.S' i)) := hd.cup i
  let u := (λₗ[C] m).inv ≫ η_ (d.S' i) (d.S i) ⊵ₗ m ≫ (αₗ (d.S' i) (d.S i) m).hom
  have e : ActionTrace.ptrace (d.S i) (d.S' i) p =
      u ≫ d.S' i ⊴ₗ p ≫ dagger u := by
    dsimp only [u, ActionTrace.ptrace]
    simp only [DaggerCategory.dagger_comp, DaggerAction.dagger_assoc, DaggerAction.acting,
      (DaggerAction.unit (C := C) m).dagger_inv, cup, DaggerCategory.dagger_dagger,
      Category.assoc]
  have pq : Positive (d.S' i ⊴ₗ p) := by
    obtain ⟨q, hq⟩ := hp
    exact ⟨d.S' i ⊴ₗ q, by rw [hq, actionHomRight_comp, DaggerAction.acted]⟩
  obtain ⟨a, ha, hw⟩ := hd.weight i
  rw [e, hw]
  refine ⟨(pq.sandwich u).real_smul ha.le, ?_⟩
  intro hi
  let := hd.simple i
  have hnonzero : η_ (d.S' i) (d.S i) ≠ 0 := by
    rw [cup]
    intro hz
    apply (exactPairing_maps_ne_zero (d.S i) (d.S' i) (id_nonzero (d.S i))).2
    apply (comp_dagger_eq_zero_iff _).mp
    rw [hz, Limits.comp_zero]
  let spl := unit_splitMono_of_ne_zero _ hnonzero
  have : Mono (η_ (d.S' i) (d.S i) ⊵ₗ m) :=
    (inferInstance : IsSplitMono ((actionRight C m).map (η_ (d.S' i) (d.S i)))).mono
  have : Mono u := by dsimp [u]; infer_instance
  have : IsIso (d.S' i ⊴ₗ p) := (actionLeft N (d.S' i)).map_isIso p
  have := pq.mono_sandwich u
  apply Preadditive.mono_of_cancel_zero
  intro Y g hg
  rw [Linear.comp_smul] at hg
  apply (cancel_mono (u ≫ d.S' i ⊴ₗ p ≫ dagger u)).mp
  rw [Limits.zero_comp]
  exact (smul_eq_zero.mp hg).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')

include hd in
/-- Positivity of the average only needs positivity on the simple frame. -/
theorem IsPositive.positive_actionAvg {m : N} (t : ∀ X : C, X ⊙ₗ m ⟶ X ⊙ₗ m)
    (ht : ∀ i, Positive (t (d.S i))) : Positive (d.actionAvg t) :=
  Positive.sum _ _ fun i => (hd.weighted_ptrace i _ (ht i)).1

include hd in
/-- A single invertible simple component suffices for strict positivity. -/
theorem IsPositive.mono_actionAvg {m : N} (t : ∀ X : C, X ⊙ₗ m ⟶ X ⊙ₗ m)
    (ht : ∀ i, Positive (t (d.S i))) (i : d.I) (hi : IsIso (t (d.S i))) :
    Mono (d.actionAvg t) := by
  have := (hd.weighted_ptrace i _ (ht i)).2 hi
  exact Positive.sum_mono (fun j => d.w j •
    ActionTrace.ptrace (d.S j) (d.S' j) (t (d.S j)))
    (fun j => (hd.weighted_ptrace j _ (ht j)).1) i

end CatLib.TensorCategory.Ocneanu.AveragingData
