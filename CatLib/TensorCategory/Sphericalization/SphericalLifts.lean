module

public import CatLib.TensorCategory.Pivotal.DualTrace
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The two normalized lifts of a simple object

Given a fourth-duality isomorphism δ on X, a lift is an isomorphism f : X ≅ X** with
f followed by its double dual equal to δ. On a simple object, the two possible signs account for every normalized lift
whenever the simple is isomorphic to its double dual. An intertwiner between opposite lifts vanishes.
-/

@[expose] public section

noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- The fiber of the normalized double-dual lift construction over X and δ. -/
abbrev NormalizedLift (X : C) (δ : X ≅ (doubleDual C).obj ((doubleDual C).obj X)) :=
  {f : X ≅ (doubleDual C).obj X // f.hom ≫ (doubleDual C).map f.hom = δ.hom}

section Linear

variable [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The double-dual functor is complex-linear on morphisms. -/
theorem doubleDual_map_smul {X Y : C} (z : ℂ) (f : X ⟶ Y) :
    (doubleDual C).map (z • f) = z • (doubleDual C).map f := by
  simp [doubleDual, rightAdjointMate]
  rfl

/-- Multiplying an isomorphism by a nonzero scalar. -/
def scaleIso {X Y : C} (f : X ≅ Y) (c : ℂ) (hc : c ≠ 0) : X ≅ Y where
  hom := c • f.hom
  inv := c⁻¹ • f.inv
  hom_inv_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]
  inv_hom_id := by simp [Linear.smul_comp, Linear.comp_smul, smul_smul, hc]

theorem sq_scale {X : C} (f : X ⟶ (doubleDual C).obj X) (c : ℂ) :
    (c • f) ≫ (doubleDual C).map (c • f) = c^2 • (f ≫ (doubleDual C).map f) := by
  rw [doubleDual_map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, pow_two]

variable {X : C} {δ : X ≅ (doubleDual C).obj ((doubleDual C).obj X)}

/-- Change the sign of the lift isomorphism. Its composite with its double dual is unchanged. -/
def NormalizedLift.opposite (f : NormalizedLift X δ) : NormalizedLift X δ := by
  refine ⟨scaleIso f.1 (-1) (by norm_num), ?_⟩
  change ((-1 : ℂ) • f.1.hom) ≫ (doubleDual C).map ((-1 : ℂ) • f.1.hom) = _
  rw [sq_scale, f.2]; norm_num

@[simp] theorem NormalizedLift.opposite_hom (f : NormalizedLift X δ) :
    f.opposite.1.hom = (-1 : ℂ) • f.1.hom := rfl

omit [MonoidalCategory C] [RightRigidCategory C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem iso_hom_ne_zero_of_simple {W Z : C} [Simple W] (e : W ≅ Z) : e.hom ≠ 0 := by
  intro h
  exact id_nonzero W (by rw [← e.hom_inv_id, h, Limits.zero_comp])

theorem NormalizedLift.opposite_ne [Simple X] (f : NormalizedLift X δ) : f.opposite ≠ f := by
  intro he
  have hc : (-1 : ℂ) • f.1.hom = (1 : ℂ) • f.1.hom := by
    rw [one_smul]
    exact congrArg (fun g : NormalizedLift X δ => g.1.hom) he
  have := smul_left_injective ℂ (iso_hom_ne_zero_of_simple f.1) hc
  norm_num at this

variable [Limits.HasKernels C] [Simple X] [FiniteDimensional ℂ (X ⟶ X)]


omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
private theorem scalar_multiple {W : C} (e : X ≅ W) (f : X ⟶ W) : ∃ c : ℂ, c • e.hom = f := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ (f ≫ e.inv)
  exact ⟨c, by simpa [Linear.smul_comp] using hc =≫ e.hom⟩

/-- Schur's lemma makes the discrepancy from the normalization scalar. A square
root corrects any isomorphism to the double dual. -/
theorem normalizedLift_exists (δ : X ≅ (doubleDual C).obj ((doubleDual C).obj X))
    (e : X ≅ (doubleDual C).obj X) : Nonempty (NormalizedLift X δ) := by
  obtain ⟨c, hc⟩ := scalar_multiple (e ≪≫ (doubleDual C).mapIso e) δ.hom
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < 2)
  have hnz : z ≠ 0 := by
    intro hz'
    have hz₀ : c = 0 := by simp [← hz, hz']
    exact iso_hom_ne_zero_of_simple δ (by simpa [hz₀] using hc.symm)
  refine ⟨⟨scaleIso e z hnz, ?_⟩⟩
  change (z • e.hom) ≫ (doubleDual C).map (z • e.hom) = _
  rw [sq_scale, hz]
  exact hc

/-- The normalized isomorphisms on a simple object differ by a unique sign. -/
theorem NormalizedLift.eq_or_opposite (f g : NormalizedLift X δ) : g = f ∨ g = f.opposite := by
  obtain ⟨c, hc⟩ := scalar_multiple f.1 g.1.hom
  have hs := g.2
  rw [← hc, sq_scale, f.2] at hs
  have hsq : c^2 = (1 : ℂ) :=
    smul_left_injective ℂ (iso_hom_ne_zero_of_simple δ) (hs.trans (one_smul ℂ δ.hom).symm)
  rcases sq_eq_one_iff.mp hsq with h | h
  · left; apply Subtype.ext; apply Iso.ext; simpa [h] using hc.symm
  · right; apply Subtype.ext; apply Iso.ext; simpa only [h, NormalizedLift.opposite_hom] using hc.symm

/-- The forgetful map on endomorphisms of a simple lift is surjective and there are
no nonzero intertwining maps between its opposite signs. -/
theorem NormalizedLift.intertwines_iff (f g : NormalizedLift X δ) (a : X ⟶ X) :
    (f.1.hom ≫ (doubleDual C).map a = a ≫ g.1.hom) ↔ a = 0 ∨ f = g := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id ℂ a
  rw [← hc, doubleDual_map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Linear.smul_comp,
    Category.comp_id, Category.id_comp]
  constructor
  · intro h
    by_cases hz : c = 0
    · left; simp [hz]
    · right; apply Subtype.ext; apply Iso.ext
      exact (smul_right_injective _ hz) h
  · rintro (h | rfl)
    · rcases smul_eq_zero.mp h with hz | hi
      · simp [hz]
      · exact False.elim (id_nonzero X hi)
    · rfl

end Linear

end CatLib
