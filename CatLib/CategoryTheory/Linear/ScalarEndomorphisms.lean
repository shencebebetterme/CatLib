/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Linear.EndScalar
public import Mathlib.CategoryTheory.Preadditive.Schur

/-! # Objects with scalar endomorphisms

The scalar action identifies the endomorphisms of such an object with the base field.
The same scalar function is used whether bijectivity is a hypothesis or an instance.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits Module
universe w v u

section Scalar

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The structure map `k → End X` of a linear category sends `a` to `a • 𝟙 X`. -/
theorem algebraMap_end_apply (X : C) (a : k) : (algebraMap k (End X) a).asHom = a • 𝟙 X := by
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

variable {X : C} (hX : Function.Bijective (algebraMap k (End X)))

include hX

/-- If `k → End X` is bijective, the identity of `X` is not zero. -/
theorem id_ne_zero_of_bijective_algebraMap : 𝟙 X ≠ 0 := by
  intro h
  have := hX.1 (a₁ := 0) (a₂ := 1) (by apply End.ext; rw [algebraMap_end_apply, algebraMap_end_apply, h]; simp)
  exact zero_ne_one this

/-- If `k → End X` is bijective, every endomorphism of `X` is a scalar multiple of the
identity. -/
theorem exists_smul_id_eq (f : X ⟶ X) : ∃ a : k, a • 𝟙 X = f := by
  obtain ⟨a, ha⟩ := hX.2 (End.of f)
  exact ⟨a, by rw [← algebraMap_end_apply]; exact congrArg End.asHom ha⟩

/-- If `k → End X` is bijective, every endomorphism of `X` is the multiple of the identity by
its scalar. -/
theorem endScalar_smul_id_eq (f : X ⟶ X) : endScalar k f • 𝟙 X = f :=
  endScalar_smul_self k (exists_smul_id_eq hX f)

/-- If `k → End X` is bijective, an endomorphism of `X` is zero exactly when its scalar is. -/
theorem endScalar_eq_zero_iff (f : X ⟶ X) : endScalar k f = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [← endScalar_smul_id_eq hX f, h, zero_smul]
  · rintro rfl
    exact endScalar_zero k X

/-- If `k → End X` is bijective, the scalar of a sum is the sum of the scalars. -/
theorem endScalar_add (f g : X ⟶ X) : endScalar k (f + g) = endScalar k f + endScalar k g := by
  have h := id_ne_zero_of_bijective_algebraMap hX
  conv_lhs => rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g, ← add_smul]
  exact endScalar_smul_id k h _

/-- If `k → End X` is bijective, the scalar of a composite is the product of the scalars. -/
theorem endScalar_comp (f g : X ⟶ X) : endScalar k (f ≫ g) = endScalar k f * endScalar k g := by
  have h := id_ne_zero_of_bijective_algebraMap hX
  conv_lhs => rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]
  exact endScalar_smul_id k h _

/-- If `k → End X` is bijective, an automorphism of `X` has a nonzero scalar. -/
theorem endScalar_ne_zero_of_isIso (f : X ⟶ X) [IsIso f] : endScalar k f ≠ 0 := by
  intro h
  have h0 : f = 0 := (endScalar_eq_zero_iff hX f).mp h
  have h1 : f ≫ inv f = (0 : X ⟶ X) ≫ inv f := congrArg (· ≫ inv f) h0
  rw [IsIso.hom_inv_id, zero_comp] at h1
  exact id_ne_zero_of_bijective_algebraMap hX h1

/-- If `k → End X` is bijective, an endomorphism of `X` is determined by its scalar. -/
theorem endScalar_injective : Function.Injective fun f : X ⟶ X => endScalar k f := by
  intro f g h
  rw [← endScalar_smul_id_eq hX f, ← endScalar_smul_id_eq hX g]
  exact congrArg (· • 𝟙 X) h

end Scalar

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- Scalar multiples of the identity parametrize all endomorphisms without repetition. -/
class HasScalarEnd (X : C) : Prop where
  bijective_smul_id : Function.Bijective fun a : k => a • 𝟙 X

variable {k} {X : C}

/-- On a nonzero object, existence of scalars already implies uniqueness. -/
theorem HasScalarEnd.of_exists_smul (hX : 𝟙 X ≠ 0) (h : ∀ f : X ⟶ X, ∃ a : k, f = a • 𝟙 X) :
    HasScalarEnd k X :=
  ⟨smul_left_injective k hX, fun f => (h f).imp fun _ e => e.symm⟩

theorem HasScalarEnd.of_bijective (h : Function.Bijective (algebraMap k (End X))) :
    HasScalarEnd k X :=
  ⟨(End.linearEquiv (R := k) (X := X)).bijective.comp h⟩

namespace HasScalarEnd

theorem bijective_algebraMap (h : HasScalarEnd k X) :
    Function.Bijective (algebraMap k (End X)) := by
  constructor
  · intro a b hab
    apply h.bijective_smul_id.1
    exact congrArg End.asHom hab
  · intro f
    obtain ⟨a, ha⟩ := h.bijective_smul_id.2 f.asHom
    exact ⟨a, End.ext ha⟩

theorem iff_bijective : HasScalarEnd k X ↔ Function.Bijective (algebraMap k (End X)) :=
  ⟨bijective_algebraMap, of_bijective⟩

theorem id_ne_zero (h : HasScalarEnd k X) : 𝟙 X ≠ 0 :=
  id_ne_zero_of_bijective_algebraMap h.bijective_algebraMap

theorem eq_smul (h : HasScalarEnd k X) (f : X ⟶ X) : f = endScalar k f • 𝟙 X :=
  (endScalar_smul_id_eq h.bijective_algebraMap f).symm

theorem exists_smul (h : HasScalarEnd k X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X :=
  ⟨_, h.eq_smul f⟩

theorem smul_id_injective (h : HasScalarEnd k X) {a b : k} (hab : a • 𝟙 X = b • 𝟙 X) : a = b :=
  h.bijective_smul_id.1 hab

theorem coeff_smul_id (h : HasScalarEnd k X) (c : k) : endScalar k (c • 𝟙 X) = c :=
  endScalar_smul_id k h.id_ne_zero c

theorem coeff_eq (h : HasScalarEnd k X) {f : X ⟶ X} {c : k} (hf : f = c • 𝟙 X) :
    endScalar k f = c := by
  rw [hf, h.coeff_smul_id]

theorem coeff_id (h : HasScalarEnd k X) : endScalar k (𝟙 X) = 1 :=
  endScalar_id k h.id_ne_zero

theorem coeff_add (h : HasScalarEnd k X) (f g : X ⟶ X) :
    endScalar k (f + g) = endScalar k f + endScalar k g := endScalar_add h.bijective_algebraMap f g

theorem coeff_eq_zero_iff (h : HasScalarEnd k X) (f : X ⟶ X) :
    endScalar k f = 0 ↔ f = 0 := endScalar_eq_zero_iff h.bijective_algebraMap f

theorem coeff_sum (h : HasScalarEnd k X) {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    endScalar k (∑ j ∈ s, f j) = ∑ j ∈ s, endScalar k (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [endScalar_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.coeff_add, ih]

variable [h : HasScalarEnd k X]

@[simp] theorem smul_id (f : X ⟶ X) : endScalar k f • 𝟙 X = f := (h.eq_smul f).symm

theorem endScalar_eq_iff {f : X ⟶ X} {c : k} : endScalar k f = c ↔ f = c • 𝟙 X :=
  ⟨fun hc => by rw [← hc, smul_id], h.coeff_eq⟩

@[simp] theorem map_id : endScalar k (𝟙 X) = 1 := h.coeff_id

@[simp] theorem map_add (f g : X ⟶ X) : endScalar k (f + g) = endScalar k f + endScalar k g :=
  h.coeff_add f g

@[simp] theorem map_comp (f g : X ⟶ X) : endScalar k (f ≫ g) = endScalar k f * endScalar k g :=
  endScalar_comp h.bijective_algebraMap f g

end HasScalarEnd

variable (k) in
/-- An object with one-dimensional endomorphisms and non-zero identity has scalar
endomorphisms. -/
theorem HasScalarEnd.of_finrank {Y : C} (h : finrank k (Y ⟶ Y) = 1) : HasScalarEnd k Y := by
  have hne : (𝟙 Y : Y ⟶ Y) ≠ 0 := by
    intro h0
    have : Subsingleton (Y ⟶ Y) :=
      ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h0, zero_comp, zero_comp]⟩
    simp [finrank_zero_of_subsingleton] at h
  refine ⟨⟨fun a b hab => smul_left_injective k hne hab, fun f => ?_⟩⟩
  exact exists_smul_eq_of_finrank_eq_one h hne f

end CatLib
