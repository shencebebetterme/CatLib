/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:10 +08:00
-/
module

public import CatLib.Classification.Modular.Etale
public import CatLib.Classification.Modular.Pointed.EtaleAction

/-! # Electric–magnetic exchange for the toric code

The isometry of the Klein group swapping the two nontrivial isotropic
lines lifts to a linear braided autoequivalence. On an arbitrary fixed
ribbon structure the lift preserves the twist exactly when the signs
of these two lines agree. This includes the choice with both signs
negative.
-/

@[expose] public section
noncomputable section
namespace CatLib.LowRankPointed.Toric
open CategoryTheory PointedBraiding CondensableAlgebraClass
open Label (toric)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

def e : toric.isotropic := ⟨Klein.x, by decide +kernel⟩
def m : toric.isotropic := ⟨Klein.y, by decide +kernel⟩

theorem generators : ∀ x : toric.isotropic, x.val = 1 ∨ x = e ∨ x = m := by decide +kernel

/-- The permutation of the two bosons, fixing the fermion. -/
def swap : Klein ≃* Klein := Shape.kleinFour.aut ⟨2, by decide⟩

@[simp] theorem swap_x : swap Klein.x = Klein.y := by decide +kernel
@[simp] theorem swap_y : swap Klein.y = Klein.x := by decide +kernel
@[simp] theorem swap_z : swap Klein.z = Klein.z := by decide +kernel

theorem isometry (g : Klein) : toric.form.q (swap g) = toric.form.q g := by
  have h : ∀ g, (Shape.kleinFour.representative ⟨0, 0⟩).q (swap g) =
    (Shape.kleinFour.representative ⟨0, 0⟩).q g := by decide +kernel
  exact congrArg root (h g)

theorem isometry_cases (u : Klein ≃* Klein) (h : ∀ g, toric.form.q (u g) = toric.form.q g) :
    u = MulEquiv.refl _ ∨ u = swap := by
  let q := (Shape.kleinFour.representative ⟨0, 0⟩).q
  have test : ∀ i, (∀ g, q (Shape.kleinFour.aut i g) = q g) →
      (∀ g, Shape.kleinFour.aut i g = g) ∨ (∀ g, Shape.kleinFour.aut i g = swap g) := by
    unfold q
    decide +kernel
  obtain ⟨i, rfl⟩ := Shape.aut_complete (s := .kleinFour) u
  exact (test i fun g => root_injective (h g)).imp MulEquiv.ext MulEquiv.ext

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (E : LinearBraidedEquivalence ℂ toric.Model C)

/-- The electric algebra class in the specified presentation. -/
def electric : CondensableAlgebraClass ℂ C := toric.etaleEquiv E e

/-- The magnetic algebra class in the specified presentation. -/
def magnetic : CondensableAlgebraClass ℂ C := toric.etaleEquiv E m

@[simp] theorem electric_ne_bot : electric E ≠ ⊥ :=
  mt (toric.etaleEquiv_eq_bot_iff E e).mp (by decide +kernel)

@[simp] theorem magnetic_ne_bot : magnetic E ≠ ⊥ :=
  mt (toric.etaleEquiv_eq_bot_iff E m).mp (by decide +kernel)

theorem distinct : electric E ≠ magnetic E :=
  fun h => (show e ≠ m by decide +kernel) ((toric.etaleEquiv E).injective h)

theorem classes (x : CondensableAlgebraClass ℂ C) :
    x = ⊥ ∨ x = electric E ∨ x = magnetic E := by
  obtain ⟨g, rfl⟩ := (toric.etaleEquiv E).surjective x
  exact (generators g).imp (toric.etaleEquiv_eq_bot_iff E _).mpr
    (Or.imp (congrArg _) (congrArg _))

theorem lift_swap : ∃ F : LinearBraidedEquivalence ℂ C C, ∀ g : Klein,
    Nonempty (F.equiv.functor.obj (toric.imageLine E g) ≅ toric.imageLine E (swap g)) :=
  (exists_equivalence_on_simples_iff (toric.imageGroup E) (toric.imageGroup E)
    (toric.imageSelf E) (toric.imageSelf E) swap).mpr isometry

/-- A braided autoequivalence of the given category itself. -/
def exchange : LinearBraidedEquivalence ℂ C C := (lift_swap E).choose

theorem exchange_line (g : Klein) :
    Nonempty ((exchange E).equiv.functor.obj (toric.imageLine E g) ≅
      toric.imageLine E (swap g)) := (lift_swap E).choose_spec g

theorem exchange_simple (g : Klein) :
    SimpleClass.equivOfEquivalence (exchange E).equiv (toric.imageIndex E g) =
      toric.imageIndex E (swap g) :=
  toric.index_map E (exchange E) swap (exchange_line E) g

@[simp] theorem exchange_electric : (exchange E).condensableClasses (electric E) = magnetic E :=
  toric.map_etaleEquiv E (exchange E) swap (exchange_line E) (x := e) (y := m) swap_x

@[simp] theorem exchange_magnetic : (exchange E).condensableClasses (magnetic E) = electric E :=
  toric.map_etaleEquiv E (exchange E) swap (exchange_line E) (x := m) (y := e) swap_y

variable (r : RibbonStructure C)

/-- Compatibility with the fixed ribbon structure, without positivity. -/
theorem exchange_preserves_iff :
    TensorCategory.PreservesTwist (exchange E).equiv.functor r.θ r.θ ↔
      toric.character E r Klein.x = toric.character E r Klein.y := by
  rw [TensorCategory.PreservesTwist, map_twist_iff_sign ℂ (toric.imageGroup E) r
    (toric.imageGroup E) r (toric.imageSelf E) (toric.imageSelf E) swap isometry
    (exchange E) (exchange_line E)]
  change (∀ g, toric.character E r (swap g) = toric.character E r g) ↔ _
  constructor
  · intro h
    exact swap_y ▸ h Klein.y
  · intro h g
    rcases Klein.cases g with rfl | rfl | rfl | rfl <;> simp [h]

theorem exchange_preserves_iff_trivialTwist :
    TensorCategory.PreservesTwist (exchange E).equiv.functor r.θ r.θ ↔
      ((electric E).TrivialTwist r ↔ (magnetic E).TrivialTwist r) := by
  rw [exchange_preserves_iff, electric, magnetic, toric.etale_trivial_iff, toric.etale_trivial_iff]
  change _ ↔ (toric.character E r Klein.x = 1 ↔ toric.character E r Klein.y = 1)
  obtain ⟨u, hu⟩ := exists_root _ (toric.character_sq E r Klein.x)
  obtain ⟨v, hv⟩ := exists_root _ (toric.character_sq E r Klein.y)
  rw [← hu, ← hv, ← root_zero (n := 2), root_injective.eq_iff, root_injective.eq_iff,
    root_injective.eq_iff]
  exact (show ∀ u v : ZMod 2, u = v ↔ (u = 0 ↔ v = 0) by decide +kernel) u v

end CatLib.LowRankPointed.Toric
