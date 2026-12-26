/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The pivotal structure of graded vector spaces: isomorphisms, traces, dimensions, twist.
-/
public import Canon.Lemmas.TensorCat.VecG.Ribbon
public import Canon.TensorCat.PivotalTwist
public import Canon.TensorCat.VecG.Pivotal

@[expose] public section
/-! # The pivotal structure of `Vec_G^ω`: traces and the twist -/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

section Iso

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

end Iso

section Traces

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The scalars of the evaluations of the two dualities of `Vec_G^ω` are inverse to each
other. -/
theorem evLScalar_mul_evScalar (g : G) : evLScalar ω g * evScalar ω g = 1 := by
  have h1 := mul_evScalar (ω := ω) g
  have h2 := inv_mul_evLScalar (ω := ω) g
  apply Additive.ofMul.injective
  have h1 := congrArg Additive.ofMul h1
  have h2 := congrArg Additive.ofMul h2
  simp only [ofMul_mul, ofMul_inv, ofMul_one] at h1 h2 ⊢
  linear_combination (norm := abel) h1 + h2

/-- The right trace of the pivotal structure closes the loop with the coevaluation of `X` and
the pairing of the basis of `X` with the dual basis. -/
theorem rightTrace_eq_coevaluation_comp_pivotalEv {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = η_ X (Xᘁ : VecG k ω) ≫ f ▷ (Xᘁ : VecG k ω) ≫ pivotalEv X :=
  PivotalCategoryB.rightTrace_ofLeftDualPairings pivotalPairing
    (fun f => whiskerRight_comp_pivotalEv f)
    whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv f

/-- The left trace of the pivotal structure closes the loop with the coevaluation of the
pivotal duality and the evaluation of `X`. -/
theorem leftTrace_eq_pivotalCoev_comp_evaluation {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = pivotalCoev X ≫ (Xᘁ : VecG k ω) ◁ f ≫ ε_ X (Xᘁ : VecG k ω) :=
  PivotalCategoryB.leftTrace_ofLeftDualPairings pivotalPairing
    (fun f => whiskerRight_comp_pivotalEv f)
    whiskerLeft_rightDualTensorIso_inv_comp_pivotalEv f

/-- The entry of the right trace of an endomorphism is the trace of its matrix. -/
theorem mat_rightTrace {X : VecG k ω} (f : X ⟶ X) (u v : PUnit) :
    mat (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) (PivotalCategoryB.rightTrace f) u v =
      (mat f).trace := by
  rw [rightTrace_eq_coevaluation_comp_pivotalEv, mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (η_ X (Xᘁ : VecG k ω)) u p * mat (f ▷ (Xᘁ : VecG k ω) ≫ pivotalEv X) p v =
        if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_rightCoev, mat_whiskerRight_comp]
    simp only [mat_pivotalEv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    by_cases hp : p.1 = p.2
    · rw [ite_eq_left hp, ite_eq_left hp, one_mul, hp]
    · rw [ite_eq_right hp, ite_eq_right hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The entry of the left trace of an endomorphism is the trace of its matrix. -/
theorem mat_leftTrace {X : VecG k ω} (f : X ⟶ X) (u v : PUnit) :
    mat (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) (PivotalCategoryB.leftTrace f) u v =
      (mat f).trace := by
  rw [leftTrace_eq_pivotalCoev_comp_evaluation, mat_comp_apply]
  have h : ∀ p : X.ι × X.ι,
      mat (pivotalCoev X) u p * mat ((Xᘁ : VecG k ω) ◁ f ≫ ε_ X (Xᘁ : VecG k ω)) p v =
        if p.1 = p.2 then mat f p.1 p.1 else 0 := by
    intro p
    rw [mat_pivotalCoev, mat_whiskerLeft_comp]
    simp only [mat_rightEv, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hp : p.1 = p.2
    · have he := congrArg Units.val (evLScalar_mul_evScalar (ω := ω) (X.deg p.1))
      rw [Units.val_mul, Units.val_one] at he
      rw [ite_eq_left hp, ite_eq_left hp, ← hp, mul_left_comm, he, mul_one]
    · rw [ite_eq_right hp, ite_eq_right hp, zero_mul]
  refine (Finset.sum_congr rfl fun p _ => h p).trans ?_
  change ∑ p : X.ι × X.ι, (if p.1 = p.2 then mat f p.1 p.1 else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

/-- The right trace of an endomorphism is the trace of its matrix, as a multiple of the
identity of the unit object. -/
theorem rightTrace_eq {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.rightTrace f = (mat f).trace • 𝟙 (𝟙_ (VecG k ω)) := by
  refine hom_ext (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) ?_
  rintro ⟨⟩ ⟨⟩
  rw [mat_rightTrace, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]

/-- The left trace of an endomorphism is the trace of its matrix, as a multiple of the
identity of the unit object. -/
theorem leftTrace_eq {X : VecG k ω} (f : X ⟶ X) :
    PivotalCategoryB.leftTrace f = (mat f).trace • 𝟙 (𝟙_ (VecG k ω)) := by
  refine hom_ext (X := 𝟙_ (VecG k ω)) (Y := 𝟙_ (VecG k ω)) ?_
  rintro ⟨⟩ ⟨⟩
  rw [mat_leftTrace, mat_smul, mat_id, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one]

/-- The pivotal structure of `Vec_G^ω` is spherical: both traces are the trace of the
matrix. -/
instance instIsSpherical : IsSpherical (VecG k ω) where
  leftTrace_eq_rightTrace f := (leftTrace_eq f).trans (rightTrace_eq f).symm

/-- The dimension of an object is the number of its basis vectors. -/
theorem dim_eq (X : VecG k ω) :
    PivotalCategoryB.dim X = (Fintype.card X.ι : k) • 𝟙 (𝟙_ (VecG k ω)) := by
  rw [PivotalCategoryB.dim, leftTrace_eq, mat_id, Matrix.trace_one]

end Traces

section Scalars

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Over a field, the scalar dimension of an object is the number of its basis vectors. -/
theorem scalarDim_eq (X : VecG k ω) :
    PivotalCategoryB.scalarDim k X = (Fintype.card X.ι : k) := by
  rw [PivotalCategoryB.scalarDim, dim_eq]
  exact endScalar_smul_id k (id_unit_ne_zero ω) _

end Scalars

end VecG

end TensorCat
