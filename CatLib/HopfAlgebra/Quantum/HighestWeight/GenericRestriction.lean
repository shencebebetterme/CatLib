/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 13:43:50 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.TypeOneCategory
public import CatLib.HopfAlgebra.Quantum.DividedPowerComparison
public import CatLib.HopfAlgebra.Quantum.WeightMonoidal
public import CatLib.TensorCategory.SubcategoryLift

/-! # Restricting Lusztig weight modules to ordinary type-one representations

An integral grading supplies a torus eigenbasis even when the parameter
has finite order. Restriction along the comparison map therefore lands in
the ordinary type-one subcategory without any genericity assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.WeightModule
open CategoryTheory ModuleRep TensorCategory
set_option backward.isDefEq.respectTransparency false

universe u
variable {k I : Type u} [Field k] {D : Datum k I}

/-- The integral weight basis witnesses the ordinary type-one condition. -/
theorem restrict_typeOne (X : WeightModule D) :
    ordinaryTypeOne D ((FiniteModuleRep.restrict k (fromOrdinary D)).obj X.obj) := by
  change Submodule.span k {v : X.obj.V | ∃ a : I → ℤ, ∀ i,
    X.obj.ρ (fromOrdinary D (K D i)) v = weight (D.param i) (a i) • v} = ⊤
  rw [eq_top_iff, ← X.p.basis.span_eq, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  refine Submodule.subset_span ⟨X.p.degree j, fun i => ?_⟩
  rw [K, fromOrdinary_gen]
  exact X.p.toral j i

/-- Forget the integral grading and restrict the action to the ordinary generators. -/
def restrict (D : Datum k I) : WeightModule D ⥤ FiniteTypeOne D :=
  (ordinaryTypeOne D).lift (forget D ⋙ FiniteModuleRep.restrict k (fromOrdinary D))
    restrict_typeOne

@[simp] theorem restrict_obj (X : WeightModule D) :
    ((restrict D).obj X).obj = (FiniteModuleRep.restrict k (fromOrdinary D)).obj X.obj := rfl

@[simp] theorem restrict_map {X Y : WeightModule D} (f : X ⟶ Y) :
    ((restrict D).map f).hom = (FiniteModuleRep.restrict k (fromOrdinary D)).map f.val := rfl

instance : (restrict D).Faithful := by unfold restrict; infer_instance

instance : (restrict D).Additive := by unfold restrict; infer_instance

instance : (restrict D).Linear k :=
  SubcategoryLift.linear (k := k) (ordinaryTypeOne D)
    (forget D ⋙ FiniteModuleRep.restrict k (fromOrdinary D)) restrict_typeOne

/-- The original integral labels give the torus eigenvalues after restriction. -/
theorem restrict_toral (X : WeightModule D) (j : X.Index) (i : I) :
    ((restrict D).obj X).obj.ρ (K D i) (X.p.basis j) =
      weight (D.param i) (X.p.degree j i) • X.p.basis j := by
  simp only [restrict_obj, FiniteModuleRep.restrict_obj_ρ, K, fromOrdinary_gen]
  exact X.p.toral j i

/-- The root-lattice weight test agrees with the specialized torus weight test. -/
theorem mem_rootWeightSpace_restrict_iff (X : WeightModule D) (v : X.obj.V) (a : I → ℤ) :
    Action.of (rootAction D ((restrict D).obj X).obj.ρ) v ∈
        weightSpace D.rootLattice (Action (rootAction D ((restrict D).obj X).obj.ρ)) (D.weight a) ↔
      HasWeight D X.obj a v := by
  rw [mem_rootWeightSpace_iff]
  simp only [restrict_obj, FiniteModuleRep.restrict_obj_ρ, K, fromOrdinary_gen]
  rfl

/-- The strong monoidal structure is inherited from bialgebra restriction. -/
instance [CharZero k] : (restrict D).Monoidal := by
  letI : (FiniteModuleRep.restrict k (fromOrdinary D)).Monoidal :=
    FiniteModuleRep.restrictMonoidal k (fromOrdinaryBialgHom D)
  exact SubcategoryLift.monoidal (ordinaryTypeOne D)
    (forget D ⋙ FiniteModuleRep.restrict k (fromOrdinary D)) restrict_typeOne

end CatLib.QuantumGroup.Lusztig.WeightModule
