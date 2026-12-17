/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:10:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InvariantAlgebra
public import CatLib.FusionCategory.SubcategoryProjector

/-! # The unit summand is an invariant-algebra direct summand

For every test object `U`, the categorical projector onto the copies of the
unit induces an `R`-linear idempotent on the graded space of columns from `U`.
Naturality identifies it with precomposition by the same projector on `U`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Precomposition
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [Abelian C] [RigidCategory C] (X : C) {U V : C} {a b : ℕ}

theorem comp_act (g : U ⟶ V) (r : invariants X a) (f : columns X V b) :
    g ≫ act X r f = act X r (g ≫ f) := by
  rw [act, act, leftUnitor_inv_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp]

variable [MonoidalPreadditive C]

/-- The full multiplicity space is contravariant in its test object over `R`. -/
def precomp (g : U ⟶ V) :
    ColumnModule X V →ₗ[InvariantAlgebra X] ColumnModule X U where
  toFun := DirectSum.map (α := columns X V) (β := columns X U)
    fun i => Preadditive.leftComp (obj X i) g
  map_add' := (DirectSum.map (α := columns X V) (β := columns X U)
    fun i => Preadditive.leftComp (obj X i) g).map_add
  map_smul' r f := by
    change DirectSum.map (α := columns X V) (β := columns X U)
      (fun i => Preadditive.leftComp (obj X i) g) (r • f) =
      r • DirectSum.map (α := columns X V) (β := columns X U)
        (fun i => Preadditive.leftComp (obj X i) g) f
    induction r using DirectSum.induction_on with
    | zero => rw [zero_smul, map_zero, zero_smul]
    | add _ _ h h' => rw [add_smul, map_add, h, h', add_smul]
    | of i r =>
      induction f using DirectSum.induction_on with
      | zero => rw [smul_zero, map_zero, smul_zero]
      | add _ _ h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
      | of j f =>
        rw [of_smul_of, DirectSum.map_of, DirectSum.map_of, of_smul_of]
        exact congrArg (DirectSum.of (columns X U) (i + j)) (comp_act X g r f)

@[simp] theorem precomp_apply (g : U ⟶ V) (f : ColumnModule X V) (i : ℕ) :
    precomp X g f i = g ≫ f i := rfl

end Precomposition

section Projection
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C] (X U : C)
open scoped Classical

/-- The natural idempotent selecting the trivial simple class. -/
def unitSummand : 𝟭 C ⟶ 𝟭 C :=
  simpleSupportProjector k (· = fusionUnitClass k)

/-- Projection onto the copies of the tensor unit, linear over the full invariant algebra. -/
def unitProjection : Module.End (InvariantAlgebra X) (ColumnModule X U) :=
  precomp X ((unitSummand k).app U)

theorem unitProjection_apply (f : ColumnModule X U) (i : ℕ) :
    unitProjection k X U f i = f i ≫ (unitSummand k).app (obj X i) :=
  ((unitSummand k).naturality (f i)).symm

theorem unitProjection_idempotent :
    unitProjection k X U * unitProjection k X U = unitProjection k X U := by
  have h : (unitSummand k).app U ≫ (unitSummand k).app U = (unitSummand k).app U :=
    NatTrans.congr_app (simpleSupportProjector_idempotent _) U
  apply LinearMap.ext
  intro f
  apply DFinsupp.ext
  intro i
  change (unitSummand k).app U ≫ (unitSummand k).app U ≫ f i = (unitSummand k).app U ≫ f i
  rw [← Category.assoc, h]

/-- The projection acts on each simple multiplicity space by zero or the identity. -/
theorem unitProjection_rep (j : SimpleClass C) :
    unitProjection k X j.rep = if j = fusionUnitClass k then 1 else 0 := by
  apply LinearMap.ext
  intro f
  apply DFinsupp.ext
  intro i
  rw [unitProjection_apply]
  change f i ≫ (simpleSupportProjector k (· = fusionUnitClass k)).app (obj X i) = _
  rw [comp_simpleSupportProjector]
  split <;> rfl

/-- Every invariant is fixed, including inhomogeneous elements of `R`. -/
theorem unitProjection_invariants : unitProjection k X (𝟙_ C) = 1 := by
  let e := fusionUnitClassRepIso (C := C) k
  have h : (unitSummand k).app (𝟙_ C) = 𝟙 (𝟙_ C) := by
    apply (cancel_epi e.hom).mp
    rw [unitSummand, comp_simpleSupportProjector, ite_eq_left rfl, Category.comp_id]
  apply LinearMap.ext
  intro f
  apply DFinsupp.ext
  intro i
  change (unitSummand k).app (𝟙_ C) ≫ f i = f i
  rw [h]
  exact Category.id_comp _

end Projection
end CatLib.Frobenius.BraidCoinvariants
