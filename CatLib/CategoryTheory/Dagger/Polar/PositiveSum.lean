/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:21:10 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Polar.DirectSum

/-! # Sums of squares with a strictly positive summand -/

@[expose] public section
noncomputable section
namespace CatLib.CStarCategory
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [CStarCategory C]
variable {X : C} {p : X ⟶ X}

theorem Positive.real_smul (h : Positive p) {d : ℝ} (hd : 0 ≤ d) :
    Positive ((d : ℂ) • p) := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨(Real.sqrt d : ℂ) • a, ?_⟩
  rw [dagger_smul, Linear.smul_comp, Linear.comp_smul, smul_smul, Complex.star_def,
    Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hd]

theorem Positive.id_add_mono (h : Positive p) : Mono (𝟙 X + p) := by
  apply Preadditive.mono_of_cancel_zero
  intro Y g eq
  rw [Preadditive.comp_add,comp_id] at eq
  have z := congrArg (· ≫ dagger g) eq
  rw [Preadditive.add_comp,assoc,Limits.zero_comp] at z
  exact (comp_dagger_eq_zero_iff g).mp ((positive_square g).zero (h.sandwich g) z).1

/-- A finite-dimensional endomorphism algebra suffices for invertibility. -/
theorem Positive.id_add_iso [FiniteDimensional ℂ (X ⟶ X)] (h : Positive p) :
    IsIso (𝟙 X + p) := by
  let := h.id_add_mono
  let a := 𝟙 X + p
  let F := Linear.rightComp ℂ X a
  have inj : Function.Injective F := fun x y hxy => (cancel_mono a).mp hxy
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.mp inj) (𝟙 X)
  change b ≫ a = 𝟙 X at hb
  exact ⟨b, (cancel_mono a).mp (by rw [assoc,hb,comp_id,id_comp]), hb⟩

theorem Positive.sum_iso [FiniteDimensional ℂ (X ⟶ X)] {ι : Type*} [Fintype ι]
    (f : ι → (X ⟶ X)) (h : ∀ i, Positive (f i)) (i : ι) (hi : f i = 𝟙 X) :
    IsIso (∑ j, f j) := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i), hi]
  exact (Positive.sum _ f h).id_add_iso

end CatLib.CStarCategory
