/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:12:39 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Simple
public import CatLib.TwoCategory.Modules.Decomposition
public import CatLib.TwoCategory.Prefusion
public import CatLib.FusionCategory.Finiteness.ModuleCategories

/-! # Finiteness for the bicategory of modules

Apply the finiteness theorem for indecomposable module categories to the
family of all simple objects. Module equivalences give actual equivalences
in the bicategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory
universe u t
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type t) [Category.{u} C] [MultifusionCategory k C]

/-- A finite family of simple module categories meets every equivalence
class of simple objects in `ModCat k C`. -/
theorem finiteSimpleObjects : FiniteSimpleObjects (ModCat.{u,u+1} k C) := by
  let J := { M : ModCat.{u,u+1} k C // SimpleObject M }
  obtain ⟨s, cover⟩ := SemisimpleModuleModel.finite_family k C
    (M := fun M : J => M.val.carrier) (fun M => M.val.semisimple)
    (fun M => ((simple_iff_indecomposable M.val).mp M.property).2)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (e i).val.val, fun i => (e i).val.property, fun M hM => ?_⟩
  obtain ⟨N, hN, ⟨a⟩⟩ := cover ⟨M, hM⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨N, hN⟩
  refine ⟨i, ?_⟩
  change Nonempty (Bicategory.Equivalence (e i).val.val M)
  rw [hi]
  exact ⟨ofModuleEquivalence a⟩

/-- Module categories form a finite presemisimple bicategory. -/
theorem finitePresemisimple : FinitePresemisimple k (ModCat.{u,u+1} k C) where
  toLocallyFiniteSemisimple := inferInstance
  toHasAdjoints := inferInstance
  decomposition := hasSimpleDecompositions
  finiteSimples := finiteSimpleObjects k C

/-- Local finite semisimplicity, adjoints, direct sums, simple decomposition
and finiteness of simple classes leave exactly the splitting of nonunital
condensation monads to check for finite semisimplicity. -/
theorem finiteSemisimple_iff_condensationComplete :
    FiniteSemisimple k (ModCat.{u,u+1} k C) ↔
      IsCondensationComplete (ModCat.{u,u+1} k C) :=
  ⟨fun h => h.complete.2, fun split =>
    finiteSemisimple_iff.mpr ⟨finitePresemisimple k C, hasFiniteSums, split⟩⟩

end CatLib.TwoCategory.ModCat
