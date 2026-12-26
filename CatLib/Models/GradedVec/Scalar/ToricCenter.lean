/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.ToricSimples
public import CatLib.Models.GradedVec.Scalar.Braided

@[expose] public section
/-! # The Drinfeld centre of vector spaces graded by the group with two elements -/

universe u v

open CategoryTheory MonoidalCategory

namespace CatLib.TensorCategory

namespace VecG

section PointData

/-- The non-trivial element of the group with two elements. -/
def zmodTwoGen : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1

/-- The non-trivial element of the group with two elements squares to the identity. -/
theorem zmodTwoGen_mul_self : zmodTwoGen * zmodTwoGen = 1 := rfl

/-- The non-trivial element of the group with two elements is not the identity. -/
theorem zmodTwoGen_ne_one : zmodTwoGen ≠ 1 := by decide

/-- The group with two elements consists of the identity and the non-trivial element. -/
theorem eq_one_or_eq_zmodTwoGen (a : Multiplicative (ZMod 2)) : a = 1 ∨ a = zmodTwoGen := by
  revert a
  decide

variable {k : Type u} [Field k]

variable {ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ}

/-- The morphism from an object to the one-dimensional object of degree `a` that reads off the
coordinate along the basis vector `j`; it is zero when `j` does not have degree `a`. -/
def coordAt (X : VecG k ω) (a : Multiplicative (ZMod 2)) (j : X.ι) : X ⟶ single k ω a :=
  ofMat (Matrix.of fun i _ => if i = j ∧ X.deg j = a then 1 else 0) (by
    intro i u h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro ⟨rfl, h'⟩
    exact h h')

/-- The morphism from the one-dimensional object of degree `a` to an object that hits the
basis vector `j`; it is zero when `j` does not have degree `a`. -/
def vectAt (X : VecG k ω) (a : Multiplicative (ZMod 2)) (j : X.ι) : single k ω a ⟶ X :=
  ofMat (Matrix.of fun _ i => if i = j ∧ X.deg j = a then 1 else 0) (by
    intro u i h
    simp only [Matrix.of_apply]
    rw [if_neg]
    rintro ⟨rfl, h'⟩
    exact h h'.symm)

/-- The matrix of the composite of `coordAt` and `vectAt` at the same basis vector has a single
non-zero entry, on the diagonal, when that basis vector has the given degree, and vanishes
otherwise. -/
theorem mat_coordAt_comp_vectAt (X : VecG k ω) (a : Multiplicative (ZMod 2)) (j i i' : X.ι) :
    mat (coordAt X a j ≫ vectAt X a j) i i' =
      if i = j ∧ i' = j ∧ X.deg j = a then 1 else 0 := by
  rw [mat_comp_apply, Fintype.sum_unique]
  change (if i = j ∧ X.deg j = a then (1 : k) else 0) *
    (if i' = j ∧ X.deg j = a then (1 : k) else 0) = _
  by_cases h1 : i = j <;> by_cases h2 : i' = j <;> by_cases h3 : X.deg j = a <;>
    simp [h1, h2, h3]

/-- The identity of an object graded by the group with two elements is the sum, over its basis
vectors, of the morphisms through the unit object or through `δ_g` that project to the basis
vector. -/
theorem id_eq_sum_coordAt_vectAt (X : VecG k ω) :
    𝟙 X = ∑ j, (coordAt X 1 j ≫ vectAt X 1 j +
      coordAt X zmodTwoGen j ≫ vectAt X zmodTwoGen j) := by
  apply mat_injective
  ext a b
  have hsum : ∀ (s : Finset X.ι) (f : X.ι → (X ⟶ X)), mat (∑ j ∈ s, f j) = ∑ j ∈ s, mat (f j) :=
    fun s f => map_sum (homSubmodule k X.deg X.deg).subtype f s
  rw [hsum, Matrix.sum_apply, mat_id, Matrix.one_apply, Finset.sum_eq_single a]
  · rw [mat_add, Matrix.add_apply, mat_coordAt_comp_vectAt, mat_coordAt_comp_vectAt]
    rcases eq_one_or_eq_zmodTwoGen (X.deg a) with h | h
    · by_cases hab : a = b
      · subst hab
        simp [h, zmodTwoGen_ne_one.symm]
      · simp [hab, Ne.symm hab]
    · by_cases hab : a = b
      · subst hab
        simp [h, zmodTwoGen_ne_one]
      · simp [hab, Ne.symm hab]
  · intro j _ hj
    rw [mat_add, Matrix.add_apply, mat_coordAt_comp_vectAt, mat_coordAt_comp_vectAt]
    simp [Ne.symm hj]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every endomorphism of a one-dimensional object is a scalar multiple of the identity. -/
theorem exists_eq_smul_id_of_single (a : Multiplicative (ZMod 2))
    (f : single k ω a ⟶ single k ω a) : ∃ c : k, f = c • 𝟙 (single k ω a) := by
  refine ⟨mat f PUnit.unit PUnit.unit, ?_⟩
  apply hom_ext
  rintro ⟨⟩ ⟨⟩
  rw [mat_smul, Matrix.smul_apply, mat_id, Matrix.one_apply_eq, smul_eq_mul, mul_one]

/-- There is no non-zero morphism between one-dimensional objects of different degrees. -/
theorem eq_zero_of_single_ne {a b : Multiplicative (ZMod 2)} (h : a ≠ b)
    (f : single k ω a ⟶ single k ω b) : f = 0 := by
  apply hom_ext
  intro i j
  exact mat_eq_zero f h

variable (k ω) in
/-- The point data of the category of vector spaces graded by the group with two elements: the
odd point object is the one-dimensional object of the non-trivial degree. -/
def zmodTwoPointData : ToricCenter.PointData k (VecG k ω) where
  g := single k ω zmodTwoGen
  m := monoIso (Equiv.prodPUnit PUnit) (fun _ => zmodTwoGen_mul_self.symm) (fun _ => 1)
  end_unit f := exists_eq_smul_id_of_single 1 f
  end_g f := exists_eq_smul_id_of_single zmodTwoGen f
  hom_unit_g f := eq_zero_of_single_ne zmodTwoGen_ne_one.symm f
  hom_g_unit f := eq_zero_of_single_ne zmodTwoGen_ne_one f
  id_unit_ne_zero h := by
    have h2 : mat (𝟙 (𝟙_ (VecG k ω))) PUnit.unit PUnit.unit =
        mat (0 : 𝟙_ (VecG k ω) ⟶ 𝟙_ (VecG k ω)) PUnit.unit PUnit.unit := by rw [h]
    rw [mat_id, Matrix.one_apply_eq, mat_zero, Matrix.zero_apply] at h2
    exact one_ne_zero h2
  decomp Y := ⟨Y.ι, inferInstance, _, _, _, _, id_eq_sum_coordAt_vectAt Y⟩

end PointData

section Braiding

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]

end Braiding

end VecG

end CatLib.TensorCategory
