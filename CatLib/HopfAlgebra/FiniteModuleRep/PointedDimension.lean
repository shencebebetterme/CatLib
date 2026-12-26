/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:36:50 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.FusionCategory.Pointed.Rank
public import CatLib.FusionCategory.Finiteness.HopfFusionTables
public import CatLib.TensorCategory.Tannaka.FiberDimension

/-! # Pointed representation categories and commutativity

For a finite-dimensional semisimple Hopf algebra over an algebraically
closed field, the forgetful functor identifies FP dimensions with
vector-space ranks. In a pointed representation category every block
of the algebra is therefore one-dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H] [IsSemisimpleRing H]
local notation "RepH" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
attribute [local instance] semisimpleFusion
local instance : Finite (SimpleClass RepH) := FiniteAbelianCategory.finite_simples (k := k)
local instance : Fintype (SimpleClass RepH) := Fintype.ofFinite _

theorem fusionFPDim_eq_finrank (X : RepH) : fusionFPDim k X = (finrank k X.V : ℝ) :=
  fusionFPDim_eq_finrank_of_tensorFunctor (forget k H) (fun _ => inferInstance) X

theorem fusionGlobalFPDim_eq_finrank : fusionGlobalFPDim (C := RepH) k = (finrank k H : ℝ) := by
  rw [fusionGlobalFPDim_eq_sum]
  rw [finrank_eq_sum_simple_sq k H]
  push_cast
  exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (fusionFPDim_eq_finrank k H i.rep)

/-- Pointedness forces all matrix blocks of the algebra to commute. -/
theorem commute_of_pointed (pointed : IsPointedTensorCategory (C := RepH)) (a b : H) : Commute a b := by
  apply (simpleBlocks k H).injective
  funext i
  apply LinearMap.ext
  intro x
  have d := fusionFPDim_rep_of_invertible k i (pointed i.rep inferInstance)
  rw [fusionFPDim_eq_finrank] at d
  have one : finrank k i.rep.V = 1 := by exact_mod_cast d
  obtain ⟨c,eq,_⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one one (i.rep.ρ a)
  simp only [simpleBlocks_apply,map_mul,Module.End.mul_apply,eq,LinearMap.smul_apply,
    LinearMap.id_apply,map_smul]

end CatLib.FiniteModuleRep
