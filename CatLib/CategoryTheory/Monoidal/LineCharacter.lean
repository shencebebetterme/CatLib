/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:24:14 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.LineScalars
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Specializing the coefficients of invertible lines

A maximal ideal of the unit endomorphism ring determines a common
specialization for all lines. Its residue field need not be the base field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
open LineScalars

/-- A field-valued character of the scalars of a linear monoidal category. -/
structure UnitCharacter (k : Type*) [Field k] (C : Type*) [Category* C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (K : Type*) [Field K]
    [Algebra k K] where
  χ : (𝟙_ C ⟶ 𝟙_ C) →ₗ[k] K
  id : χ (𝟙 _) = 1
  comp : ∀ f g, χ (f ≫ g) = χ f * χ g

namespace UnitCharacter

variable (k : Type*) [Field k] {C : Type*} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C]

open scoped QuotientGroup in
/-- Every nonzero unit admits a specialization into a field extension. -/
theorem exists_field (hn : ¬ IsZero (𝟙_ C)) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra k K), Nonempty (UnitCharacter k C K) := by
  let R := End (𝟙_ C)
  let : CommRing R := { (inferInstance : Ring (End (𝟙_ C))) with
    mul_comm := fun f g => End.ext (tensorUnit_comp_comm g.asHom f.asHom) }
  have : Nontrivial R := ⟨1,0, fun h => hn ((IsZero.iff_id_eq_zero _).mpr
    (congrArg End.asHom h))⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  let φ := Ideal.Quotient.mkₐ k m
  refine ⟨R ⧸ m, inferInstance, inferInstance,
    ⟨⟨φ.toLinearMap.comp (End.linearEquiv (R := k)).symm.toLinearMap, map_one φ, ?_⟩⟩⟩
  intro f g
  rw [mul_comm]
  exact map_mul φ (End.of g) (End.of f)

variable {k} [MonoidalPreadditive C] [MonoidalLinear k C]
    {K : Type*} [Field K] [Algebra k K] (t : UnitCharacter k C K) {X Y Z : C}

/-- Evaluation on a line first uses the canonical identification of
its endomorphisms with the scalars. -/
def value (h : IsTensorInvertible X) : (X ⟶ X) →ₗ[k] K :=
  t.χ.comp (coord k h).toLinearMap

@[simp] theorem value_id (h : IsTensorInvertible X) : t.value h (𝟙 _) = 1 := by
  simp [value, t.id]

theorem value_comp (h : IsTensorInvertible X) (f g : X ⟶ X) :
    t.value h (f ≫ g) = t.value h f * t.value h g := by
  simp [value, coord_comp, t.comp]

theorem value_tensor [BraidedCategory C] (hx : IsTensorInvertible X)
    (hy : IsTensorInvertible Y) (hz : IsTensorInvertible Z)
    (i : X ⊗ Y ≅ Z) (f : X ⟶ X) (g : Y ⟶ Y) :
    t.value hz (i.inv ≫ (f ⊗ₘ g) ≫ i.hom) = t.value hx f * t.value hy g := by
  change t.χ (coord k hz _) = _
  rw [coord_tensor k hx hy hz, t.comp]
  rfl

end UnitCharacter
end CatLib
