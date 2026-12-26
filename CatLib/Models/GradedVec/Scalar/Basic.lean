/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Graded vector spaces in the matrix model: entries of the matrices of morphisms.
-/
public import CatLib.Models.GradedVec.Scalar

@[expose] public section
/-! # Matrix entries of morphisms of `Vec_G^ω` -/

universe u v

open CategoryTheory

namespace CatLib.TensorCategory

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ} {X Y : VecG k ω}

@[simp]
theorem mat_id_apply (X : VecG k ω) (i j : X.ι) : mat (𝟙 X) i j = if i = j then 1 else 0 :=
  Matrix.one_apply

theorem mat_id_apply_self (X : VecG k ω) (i : X.ι) : mat (𝟙 X) i i = 1 :=
  Matrix.one_apply_eq i

@[simp]
theorem mat_zero_apply (i : X.ι) (j : Y.ι) : mat (0 : X ⟶ Y) i j = 0 := rfl

@[simp]
theorem mat_neg_apply (f : X ⟶ Y) (i : X.ι) (j : Y.ι) : mat (-f) i j = -mat f i j := rfl

@[simp]
theorem mat_smul_apply (a : k) (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    mat (a • f) i j = a * mat f i j := rfl

/-- The matrix of a morphism, as a linear map. -/
def matLinear (X Y : VecG k ω) : (X ⟶ Y) →ₗ[k] Matrix X.ι Y.ι k :=
  (homSubmodule k X.deg Y.deg).subtype

theorem matLinear_injective : Function.Injective (matLinear X Y) := mat_injective

theorem mat_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    mat (∑ j ∈ s, f j) = ∑ j ∈ s, mat (f j) :=
  map_sum (matLinear X Y) f s

@[simp]
theorem mat_sum_apply {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) (i : X.ι) (j : Y.ι) :
    mat (∑ l ∈ s, f l) i j = ∑ l ∈ s, mat (f l) i j := by
  rw [mat_sum, Matrix.sum_apply]

/-- Every basis vector of the target of an isomorphism has the degree of a basis vector of
the source. -/
theorem exists_deg_eq_of_iso [Nontrivial k] (e : X ≅ Y) (j : Y.ι) :
    ∃ i : X.ι, X.deg i = Y.deg j := by
  by_contra h
  have h0 : ∀ i : X.ι, mat e.hom i j = 0 := fun i =>
    mat_eq_zero e.hom (fun hij => h ⟨i, hij⟩)
  have h1 := congrArg (fun f => mat f j j) e.inv_hom_id
  simp only [mat_id_apply_self] at h1
  rw [mat_comp_apply] at h1
  simp only [h0, mul_zero, Finset.sum_const_zero] at h1
  exact zero_ne_one h1

/-- A diagonal morphism is the identity exactly when all its scalars are `1`. -/
theorem mono_refl_eq_id_iff (X : VecG k ω) (s : X.ι → k) :
    mono (Equiv.refl X.ι) (Obj.DegPreserving.refl X) s = 𝟙 X ↔ ∀ i, s i = 1 := by
  constructor
  · intro h i
    have h1 := congrArg (fun f => mat f i i) h
    simp only [mat_id_apply_self] at h1
    rw [← h1, mat_mono_apply]
    exact (ite_eq_left rfl).symm
  · intro h
    rw [id_eq_mono]
    exact mono_congr (fun _ => rfl) h

end VecG

end CatLib.TensorCategory
