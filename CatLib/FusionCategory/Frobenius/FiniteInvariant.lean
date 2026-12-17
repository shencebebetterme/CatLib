/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:39:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Unitization
public import CatLib.FusionCategory.Frobenius.SimpleQuotient
public import CatLib.FusionCategory.Frobenius.StableIdeal
public import CatLib.FusionCategory.Frobenius.PeriodicAlgebra

/-! # A finite invariant for an epic braided commutative multiplication

Lemma 2.2 in the case needed for Proposition 2.3. Pass to a simple
quotient and adjoin a unit. The simple ideal in the resulting regular
module has epic multiplication. The stable radical argument produces
a nonzero invariant. Projectivity lifts the invariant to the original
algebra object.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] {A : C}

namespace Unitization
variable (m : A ⊗ A ⟶ A) (hn : 𝟙 A ≠ 0)
    (ha : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m)
    (simple : ∀ {Y} (j : Y ⟶ A) [Mono j], j ≠ 0 →
      (∃ a : Y ⊗ A ⟶ Y, a ≫ j = j ▷ A ≫ m) → Epi j)
local notation "U" => (𝟙_ C) ⊞ A

include hn simple in
theorem ideal_simple : letI := monObj m ha; Simple (ideal m ha) := by
  let := monObj m ha
  let F := (rightModuleMonad (U)).forget
  constructor
  intro T g mono
  have hg : Mono g.f := F.map_mono g
  constructor
  · intro iso hz
    have eq := (IsIso.inv_hom_id g).symm.trans
      ((congrArg (fun f ↦ inv g ≫ f) hz).trans comp_zero)
    exact hn (congrArg (fun f : ideal m ha ⟶ ideal m ha ↦ f.f) eq)
  · intro h
    have ng : g.f ≠ 0 := fun hz ↦ h (Monad.Algebra.Hom.ext hz)
    have epi : Epi g.f := by
      refine simple g.f ng ⟨T.A ◁ (biprod.inr : A ⟶ U) ≫ T.a, ?_⟩
      rw [Category.assoc, ← RightModules.hom_comm (U) g]
      change T.A ◁ (biprod.inr : A ⟶ U) ≫ g.f ▷ (U) ≫ action m = _
      rw [whisker_exchange_assoc, action_inr]
    let : IsIso (F.map g) := isIso_of_mono_of_epi g.f
    exact isIso_of_reflects_iso g F

include hn ha simple in
theorem invariant [IsAlgClosed k] [Epi m] : ∃ f : 𝟙_ C ⟶ A, f ≠ 0 := by
  let := monObj m ha
  let : Simple (ideal m ha) := ideal_simple k m hn ha simple
  let : Mono (inclusion m ha) :=
    (rightModuleMonad (U)).forget.mono_of_mono_map
      (show Mono ((rightModuleMonad (U)).forget.map (inclusion m ha)) from
        inferInstanceAs (Mono (biprod.inr : A ⟶ U)))
  have nz : 𝟙 (U) ≠ 0 := by
    intro h
    exact hn (by rw [← biprod.inr_snd (X := 𝟙_ C) (Y := A),
      ← Category.id_comp (biprod.snd : (U) ⟶ A), h, zero_comp, comp_zero])
  exact invariant_of_simple_ideal k (inclusion m ha) (inclusion_epi m ha)
    biprod.fst biprod.snd biprod.total nz

end Unitization

variable [IsAlgClosed k] [BraidedCategory C]

/-- Every nonzero finite object with an associative, epic, braided
commutative multiplication contains the tensor unit. -/
theorem invariant_of_epic_mul (m : A ⊗ A ⟶ A) [Epi m] (nz : ¬ IsZero A)
    (ha : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m)
    (hc : (β_ A A).hom ≫ m = m) : ∃ f : 𝟙_ C ⟶ A, f ≠ 0 := by
  by_contra! hu
  obtain ⟨X, u, hn, ep, ass, _, no, simple⟩ :=
    exists_simple_quotient k m (fun h ↦ nz (by rwa [IsZero.iff_id_eq_zero])) ha hc hu
  obtain ⟨f, hf⟩ := Unitization.invariant k u hn ass simple
  exact hf (no f)

theorem finiteInvariantProperty (D : Type*) [Category* D] [FusionCategory ℂ D] [BraidedCategory D] :
    GradedColumn.FiniteInvariantProperty D := by
  intro X m nz epi ha hc
  exact invariant_of_epic_mul ℂ m nz ha hc

end CatLib.Frobenius
