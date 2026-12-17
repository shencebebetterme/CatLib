/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:27:45 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.FusionCategory.Dimension.Gap
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # Completely anisotropic representatives by finite condensation

For a proper condensation the dimension drops by a factor of at least four.
The natural measure `⌊FPdim(C)⌋₊` therefore decreases strictly, even for categories
of nonintegral dimension. See DMNO, §5, on completely anisotropic categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

/-- Every connected étale `A` is isomorphic to `𝟙` as an algebra object. -/
def IsCompletelyAnisotropic (k : Type*) [Field k] (C : Type*) [Category* C]
    [FusionCategory k C] [BraidedCategory C] : Prop :=
  ∀ (A : C) [MonObj A], IsConnectedEtaleAlgebraObject k A → Nonempty (Mon.trivial C ≅ Mon.mk A)

section
variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (nd : IsMugerNondegenerate C)

include nd in
/-- A nontrivial connected étale algebra forces `4 FPdim(C_A⁰) ≤ FPdim(C)`. -/
theorem LocalModules.four_mul_globalFPDim_le (proper : ¬ Nonempty (Mon.trivial C ≅ Mon.mk A)) :
    letI := LocalModules.braidedFusion k A h
    letI := (LocalModules.braidedFusion k A h).rigid
    4 * fusionGlobalFPDim (C := LocalModules A) k ≤ fusionGlobalFPDim (C := C) k := by
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  have d := two_le_fusionFPDim_of_nontrivial_algebra k A h.not_isZero proper
  have eq := (eq_div_iff (by positivity : fusionFPDim k A ^ 2 ≠ 0)).mp
    (LocalModules.globalFPDim k A h nd)
  rw [← eq, mul_comm]
  exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith [one_le_fusionGlobalFPDim k (LocalModules A)])

end

namespace Witt
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- A step `C ↝ C_A⁰` remembers that the algebra is nontrivial. -/
inductive Step : Model k → Model k → Prop
  | condense (X : Model k) (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)
      (proper : ¬ Nonempty (Mon.trivial X.C ≅ Mon.mk A)) : Step X (X.condense A h)

/-- A finite sequence of proper connected étale condensations, possibly empty. -/
abbrev Reduces := _root_.Relation.ReflTransGen (Step (k := k))

/-- Every step preserves the Witt class. -/
theorem Step.class_eq {X Y : Model k} (h : Step X Y) : classOf X = classOf Y := by
  cases h with
  | condense A h _ => exact condensation X A h

/-- Witt invariance along a finite sequence of condensations. -/
theorem Reduces.class_eq {X Y : Model k} (h : Reduces X Y) : classOf X = classOf Y := by
  induction h with
  | refl => rfl
  | tail _ s ih => exact ih.trans s.class_eq

/-- The integer part of the global dimension gives a termination measure. -/
def Model.height (X : Model k) : ℕ := ⌊fusionGlobalFPDim (C := X.C) k⌋₊

theorem Step.height_lt {X Y : Model k} (s : Step X Y) : Y.height < X.height := by
  cases s with
  | condense A h proper =>
    let := LocalModules.braidedFusion k A h
    let := (LocalModules.braidedFusion k A h).rigid
    have low := one_le_fusionGlobalFPDim k (LocalModules A)
    have drop := LocalModules.four_mul_globalFPDim_le k A h X.nd proper
    apply Nat.le_floor
    rw [Nat.cast_succ]
    change (⌊fusionGlobalFPDim (C := LocalModules A) k⌋₊ : ℝ) + 1 ≤ _
    linarith [Nat.floor_le (show 0 ≤ fusionGlobalFPDim (C := LocalModules A) k by linarith)]

/-- Proper condensation has no infinite descending chain. -/
theorem wellFounded_condensation : WellFounded (fun Y X : Model k => Step X Y) :=
  Subrelation.wf (fun {_ _} h => Step.height_lt h) (measure (Model.height (k := k))).wf

/-- The terminal categories for condensation are precisely the completely anisotropic ones. -/
theorem anisotropic_iff_terminal (X : Model k) :
    IsCompletelyAnisotropic k X.C ↔ ∀ Y, ¬ Step X Y := by
  constructor
  · intro h Y s
    cases s with
    | condense A ha proper => exact proper (h A ha)
  · intro h A inst ha
    by_contra hn
    exact h _ (.condense X A ha hn)

/-- Every nondegenerate braided fusion category admits an actual finite sequence
`C ↝ ⋯ ↝ D` to a completely anisotropic braided fusion category in its Witt class. -/
theorem exists_anisotropic_reduction (X : Model k) :
    ∃ Y, Reduces X Y ∧ IsCompletelyAnisotropic k Y.C ∧ classOf X = classOf Y := by
  classical
  induction X using (wellFounded_condensation (k := k)).induction with
  | h X ih =>
    by_cases t : IsCompletelyAnisotropic k X.C
    · exact ⟨X, .refl, t, rfl⟩
    rw [anisotropic_iff_terminal] at t
    push Not at t
    obtain ⟨Z,s⟩ := t
    obtain ⟨Y,r,a,e⟩ := ih Z s
    exact ⟨Y, .head s r, a, s.class_eq.trans e⟩

end Witt
end CatLib
