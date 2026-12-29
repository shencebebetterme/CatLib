/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:37:47 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleRecurrence
public import CatLib.Models.SlTwo.AlgebraGraphs
public import CatLib.Models.SlTwo.FundamentalTower
public import CatLib.FusionCategory.Frobenius.ActionGraphIso

/-! # Identifying module categories from an algebra at a vertex

The regular vertex determines the underlying algebra by its simple
multiplicities. An isomorphism of the entire spin-half graph lifts
to a module equivalence by duality and the fundamental tower.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

theorem RightModules.moduleActionMatrix_regular_column (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A) [Simple (RightModules.regular A)]
    (X : C) (i : SimpleClass (RightModules A)) :
    moduleActionMatrix k X i (SimpleClass.of (RightModules.regular A)) =
      (Module.finrank k ((rightModuleMonad A).free.obj X ⟶ i.rep) : ℤ) := by
  let m := SimpleClass.of (RightModules.regular A)
  let t : m.rep ≅ RightModules.regular A := SimpleClass.repOfIso _
  let F := (rightModuleMonad A).free
  change (Module.finrank k (i.rep ⟶ X ⊙ₗ m.rep) : ℤ) = _
  erw [(Linear.homCongr k (Iso.refl i.rep) ((actionLeft (RightModules A) X).mapIso t)).finrank_eq]
  let := RightModules.finiteAbelian_of_separable k A sep
  exact congrArg Nat.cast ((RightModules.semisimple_of_fusion k sep (F.obj X)).finrank_simple_swap k i)

theorem RightModules.moduleActionMatrix_regular (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (A : C) [MonObj A] (sep : IsSeparableAlgebraObject A) [Simple (RightModules.regular A)]
    (X : C) :
    moduleActionMatrix k X (SimpleClass.of (RightModules.regular A)) (SimpleClass.of (RightModules.regular A)) =
      (Module.finrank k (X ⟶ A) : ℤ) := by
  let m := SimpleClass.of (RightModules.regular A)
  let t : m.rep ≅ RightModules.regular A := SimpleClass.repOfIso _
  rw [RightModules.moduleActionMatrix_regular_column k A sep,
    (Linear.homCongr k (Iso.refl _) t).finrank_eq]
  exact congrArg Nat.cast (LinearAdjunction.homEquiv k
    (RightModules.freeAdjunction A) X (RightModules.regular A)).finrank_eq.symm

namespace SlTwo.SU2
variable {k : ℕ} (hk : 1 ≤ k)
    {M : Type*} [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction (SU2 k) M]
    [LinearModuleCategory (SU2 k) M ℂ] [FiniteAbelianCategory ℂ M]
    (ss : ∀ m : M, IsFiniteSemisimple m)
    (irr : IsIndecomposableSemisimpleAction (C:=SU2 k) (M:=M))
    (A : Mon (SU2 k)) (sep : IsSeparableAlgebraObject A.X)
    (dim : Module.finrank ℂ (𝟙_ (SU2 k) ⟶ A.X) = 1)

local notation "X" => line k (Fin.mk 1 (Nat.lt_succ_of_le hk))
include ss irr sep dim in
theorem module_equiv_of_action
    (e : SimpleClass M ≃ SimpleClass (RightModules A.X))
    (adj : ∀ s t, moduleActionMatrix ℂ (X) (e t) (e s) = moduleActionMatrix ℂ (X) t s) :
    Nonempty (ModuleEquivalence (SU2 k) M (RightModules A.X)) := by
  let := RightModules.linearModuleCategory ℂ A.X
  let := RightModules.finiteAbelian_of_separable ℂ A.X sep
  let tt := RightModules.semisimple_of_fusion ℂ sep
  let := RightModules.simple_regular_of_finrank_one ℂ A.X (tt _) dim
  let : Nonempty (SimpleClass M) := ⟨e.symm (SimpleClass.of (RightModules.regular A.X))⟩
  obtain ⟨E,_⟩ := (data k).spinHalf_recognition hk ss tt irr
    (RightModules.indecomposable_of_separable_of_finrank_one ℂ A.X sep dim) e adj
  exact ⟨E⟩

end SlTwo.SU2
end CatLib
