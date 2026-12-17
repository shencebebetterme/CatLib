/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:56:39 +08:00
-/
import CatLib.FusionCategory.Finiteness.PointedRank

/-! # Braiding, ribbon and pointed rank-finiteness clients -/

open CategoryTheory CatLib
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]

example (C : Type*) [Category* C] [FusionCategory k C] (X : C) [Simple X] :
    Finite (HalfBraiding X) := finite_halfBraidings k X

example (C : Type*) [Category* C] [FusionCategory k C] :
    Finite (BraidedCategory C) ∧ Finite (RibbonChoices C) :=
  ⟨finite_braidings k C,finite_ribbonChoices k C⟩

example (n : ℕ) : Finite (PointedRank.RibbonModel k n) := PointedRank.finite_ribbonModels k n

example {n : ℕ} (C : Type*) [Category.{u} C] [PointedFusionCategory k C]
    [BraidedCategory C] (e : Fin n ≃ SimpleClass C) (r : RibbonStructure C) :
    ∃ a : PointedRank.RibbonModel k n, letI := a.2.1
      ∃ E : PointedRank.space a.1 ≌ C, E.functor.Linear k ∧ Nonempty E.functor.Braided ∧
        ∀ X, E.functor.map (a.2.2.θ.hom.app X) = r.θ.hom.app (E.functor.obj X) := by
  obtain ⟨s,hs⟩ := PointedRank.finite_pointed_ribbon_of_rank k n
  obtain ⟨a,_,ha⟩ := hs C e r
  exact ⟨a,ha⟩

#print axioms halfBraidingClass_injective
#print axioms finite_halfBraidings
#print axioms finite_braidings
#print axioms finite_tensorIdentityAut
#print axioms finite_ribbonStructures
#print axioms RibbonStructure.pullback
#print axioms RibbonStructure.map_pullback
#print axioms finite_ribbonChoices
#print axioms exists_ribbonChoices
#print axioms PointedRank.finite_models
#print axioms PointedRank.exists_model
#print axioms PointedRank.finite_ribbonModels
#print axioms PointedRank.finite_pointed_ribbon_of_rank
