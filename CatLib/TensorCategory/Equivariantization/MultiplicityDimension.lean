/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:00:54 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.StabilizerCentral
public import CatLib.TensorCategory.Equivariantization.OrbitDimension
public import Mathlib.RepresentationTheory.Irreducible

/-! # FP dimension in terms of a stabilizer representation

The correspondence used in EGNO 4.15.9 identifies the representation with
the multiplicity space, with its induced stabilizer action. The formula for a
given pair does not require the classification of all such pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction GrothendieckRing
attribute [local instance] isTensorCategory

variable (k : Type*) [Field k] [IsAlgClosed k] {G C : Type*} [Group G] [Finite G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsTensorCategory k C] [TensorGroupAction k G C]
    [Fintype (SimpleClass C)] {X : C} [Simple X] {Y : EquivariantObject G C} [Simple Y]
    {V : Type*} [AddCommGroup V] [Module k V]

/-- An irreducible representation corresponding to `Y` yields a nonzero
map into its carrier. The orbit count and Proposition 4.5.7 give (4.23). -/
theorem compositionFPDim_of_stabilizerRepresentation
    (ρ : Representation k (StabilizerLift G X) V) [ρ.IsIrreducible]
    (e : ρ.Equiv (StabilizerLift.multiplicityRepresentation k X Y)) :
    letI := finiteSimpleClasses k G C
    letI := Fintype.ofFinite (SimpleClass (EquivariantObject G C))
    (compositionPositiveBasis k).fpDim (of Y) =
      (Module.finrank k V : ℝ) * (simpleStabilizer G X).index *
        (compositionPositiveBasis k).fpDim (of X) := by
  have := IsSimpleModule.nontrivial (MonoidAlgebra k (StabilizerLift G X)) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : ρ.asModule)
  let a := ρ.asModuleEquiv.trans e.toLinearEquiv
  have nz : a v ≠ 0 := fun h => hv (a.injective (h.trans (map_zero a).symm))
  rw [e.toLinearEquiv.finrank_eq]
  exact compositionFPDim_simple k (Y := Y) nz

end CatLib.EquivariantObject
