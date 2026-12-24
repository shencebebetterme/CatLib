/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:13:05 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurAlgebra

/-! # Scalar endomorphisms and the mass of a dagger algebra unit

In a C*-tensor category with scalar unit, every nonzero vector out
of the unit has strictly positive squared norm. If the endomorphisms
of its target commute, all vectors are multiples of it.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory Limits
open scoped ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  {A : C}

/-- The scalar-unit axiom alone, independent of semisimplicity. -/
abbrev ScalarUnit (C : Type*) [Category* C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C] :=
  Function.Bijective (algebraMap ℂ (End (𝟙_ C)))

variable (s : ScalarUnit C)

def scalar : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[ℂ] ℂ :=
  End.linearEquiv.symm.trans (AlgEquiv.ofBijective (Algebra.ofId ℂ _) s).symm.toLinearEquiv

theorem scalar_id (s : ScalarUnit C) (z : ℂ) : scalar s (z • 𝟙 (𝟙_ C)) = z :=
  (scalar s).apply_symm_apply z

theorem scalar_eq (s : ScalarUnit C) (f : 𝟙_ C ⟶ 𝟙_ C) : scalar s f • 𝟙 (𝟙_ C) = f :=
  (scalar s).symm_apply_apply f

theorem id_unit (s : ScalarUnit C) : 𝟙 (𝟙_ C) ≠ 0 := by
  intro h
  have e := scalar_id s 1
  simp [h] at e

/-- Commutativity of ordinary composition on the given object. -/
def Commuting (A : C) := ∀ x y : A ⟶ A, x ≫ y = y ≫ x

variable [CStarCategory C]

theorem scalar_star (s : ScalarUnit C) (f : 𝟙_ C ⟶ 𝟙_ C) :
    scalar s (dagger f) = star (scalar s f) := by
  conv_lhs => rw [← scalar_eq s f,dagger_smul,DaggerCategory.dagger_id,scalar_id]

theorem scalar_square (s : ScalarUnit C) {f : 𝟙_ C ⟶ A} (n : f ≠ 0) :
    0 < scalar s (f ≫ dagger f) := by
  have p : scalar s (f ≫ dagger f) ≠ 0 :=
    (map_ne_zero_iff _ (scalar s).injective).mpr (mt (comp_dagger_eq_zero_iff f).mp n)
  obtain ⟨z,e⟩ := comp_dagger_positive f
  have a : scalar s (f ≫ dagger f) = scalar s z * star (scalar s z) := by
    rw [e]
    conv_lhs =>
      rw [← scalar_eq s z,dagger_smul,DaggerCategory.dagger_id,Linear.smul_comp,
        id_comp,smul_smul,scalar_id]
  exact lt_of_le_of_ne (by rw [a]; exact mul_star_self_nonneg _) p.symm

theorem vector_scalar (s : ScalarUnit C) (h : Commuting A) {f : 𝟙_ C ⟶ A} (n : f ≠ 0)
    (g : 𝟙_ C ⟶ A) :
    scalar s (f ≫ dagger f) • g = scalar s (g ≫ dagger f) • f := by
  have t (x y : 𝟙_ C ⟶ A) : scalar s (x ≫ dagger f) • y = (x ≫ dagger f) ≫ y := by
    conv_rhs => rw [← scalar_eq s (x ≫ dagger f),Linear.smul_comp,id_comp]
  have cancel (x y : 𝟙_ C ⟶ A) (e : dagger f ≫ x = dagger f ≫ y) : x = y := by
    apply smul_right_injective _ (scalar_square s n).ne'
    dsimp only
    rw [t,t,assoc,assoc,e]
  rw [t,t]
  apply cancel
  simpa only [assoc] using h (dagger f ≫ f) (dagger f ≫ g)

theorem connected_of_commuting (s : ScalarUnit C) (h : Commuting A)
    {f : 𝟙_ C ⟶ A} (n : f ≠ 0) : Module.finrank ℂ (𝟙_ C ⟶ A) = 1 := by
  rw [finrank_eq_one_iff_of_nonzero' f n]
  intro g
  refine ⟨(scalar s (f ≫ dagger f))⁻¹ * scalar s (g ≫ dagger f),?_⟩
  rw [mul_smul,← vector_scalar s h n,inv_smul_smul₀ (scalar_square s n).ne']

end CatLib.QuantumSchur
