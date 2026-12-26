/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.SquaredNorm
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.Pivotal.Chosen
public import CatLib.TensorCategory.UnitScalar

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The product of the two quantum traces at a simple object
-/

open CategoryTheory MonoidalCategory

namespace CatLib

universe w v u
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C]

/-- At an object with scalar endomorphisms the product of the left trace of an isomorphism with the
double dual and the right trace of its inverse does not depend on the isomorphism. -/
theorem squaredNormOfIso_independent_of_scalar {X : C} [HasScalarEnd k X]
    (ψ a : X ≅ (doubleDual C).obj X) : squaredNormOfIso k ψ = squaredNormOfIso k a := by
  change endScalar k (quantumTraceToDoubleDual ψ.hom) * endScalar k (inverseQuantumTrace ψ.inv) =
    endScalar k (quantumTraceToDoubleDual a.hom) * endScalar k (inverseQuantumTrace a.inv)
  set c := endScalar k (a.hom ≫ ψ.inv) with hc
  set d := endScalar k (ψ.hom ≫ a.inv) with hd
  have hdc : d * c = 1 := by
    rw [hd, hc, ← HasScalarEnd.map_comp]
    simp
  have ha : a.hom = c • ψ.hom := by
    rw [← Category.comp_id a.hom, ← ψ.inv_hom_id, ← Category.assoc,
      ← HasScalarEnd.smul_id (k := k) (a.hom ≫ ψ.inv), Linear.smul_comp, Category.id_comp]
  have ha' : a.inv = d • ψ.inv := by
    rw [← Category.id_comp a.inv, ← ψ.inv_hom_id, Category.assoc,
      ← HasScalarEnd.smul_id (k := k) (ψ.hom ≫ a.inv), Linear.comp_smul, Category.comp_id]
  have hl : quantumTraceToDoubleDual a.hom = c • quantumTraceToDoubleDual ψ.hom := by
    simp [quantumTraceToDoubleDual, leftQuantumTrace, ha]
  have hr : inverseQuantumTrace a.inv = d • inverseQuantumTrace ψ.inv := by
    simp [inverseQuantumTrace, ha']
  rw [hl, hr, endScalar_smul, endScalar_smul, mul_mul_mul_comm, mul_comm c, hdc, one_mul]

/-- For a split simple object, any double-dual comparison computes its squared norm. -/
theorem squaredNorm_eq_of_scalar {X : C} [Simple X] [HasScalarEnd k X]
    (e : X ≅ (doubleDual C).obj X) : squaredNorm k X = squaredNormOfIso k e :=
  squaredNorm_eq_of_forall k e fun a => squaredNormOfIso_independent_of_scalar k a e

end CatLib
