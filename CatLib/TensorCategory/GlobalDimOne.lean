/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Fusion categories of global dimension one have one simple object.
-/
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.TensorCategory.UnitHom
public import Mathlib.Algebra.Algebra.Hom.Rat
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section
open CatLib
/-! # Fusion categories of global dimension one -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace CatLib.TensorCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]

omit [RightRigidCategory C] in
/-- In a fusion category whose simple objects are all isomorphic to the unit object, the identity
of every object is a finite sum of morphisms through the unit object. -/
theorem exists_sum_comp_eq_id_of_forall_iso_unit (k : Type w) [Field k] [IsAlgClosed k]
    [Linear k C] [AdmitsFusion k C] (h : ∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C)) (X : C) :
    ∃ (n : ℕ) (i : Fin n → (𝟙_ C ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ C)), ∑ j, p j ≫ i j = 𝟙 X := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨φ⟩⟩ := CatLib.HasSimpleBiproducts.decompose X
  have e : ∀ j, S j ≅ 𝟙_ C := fun j => (h (S j) (hS j)).some
  refine ⟨n, fun j => (e j).inv ≫ b.ι j ≫ φ.inv, fun j => φ.hom ≫ b.π j ≫ (e j).hom, ?_⟩
  calc ∑ j, (φ.hom ≫ b.π j ≫ (e j).hom) ≫ (e j).inv ≫ b.ι j ≫ φ.inv
      = ∑ j, φ.hom ≫ (b.π j ≫ b.ι j) ≫ φ.inv := by simp
    _ = φ.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ φ.inv := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 X := by
        rw [IsBilimit.total hb]
        simp

end CatLib.TensorCategory
