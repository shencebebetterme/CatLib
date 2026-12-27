/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:41:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DynkinIso
public import CatLib.FusionCategory.Frobenius.ModuleDynkin
public import CatLib.FusionCategory.Finiteness.ModuleTables
public import CatLib.TensorCategory.Module.ModuleEquivalence

/-! # Reindexing graphs of module actions

Comparison of the graphs of two actions can be performed directly on
the integral matrices, independently of the enumerations of the vertices.
-/

@[expose] public section
namespace CatLib.RootedGraph
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u v
variable (k : Type*) [Field k]
    {C M N : Type*} [Category* C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    {G : RootedGraph.{u}} {H : RootedGraph.{v}} (a : SimpleClass M ≃ G.V) (b : SimpleClass N ≃ H.V)
    (X : C)
    (ga : ∀ i j, G.adj (a i) (a j) = Module.finrank k (j.rep ⟶ X ⊙ₗ i.rep))
    (gb : ∀ i j, H.adj (b i) (b j) = Module.finrank k (j.rep ⟶ X ⊙ₗ i.rep))
include ga gb

theorem unrootedIso_iff_action :
    G.UnrootedIso H ↔ ∃ e : SimpleClass M ≃ SimpleClass N, ∀ s t,
      moduleActionMatrix k X (e t) (e s) = moduleActionMatrix k X t s := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨a.trans (u.trans b.symm),fun i j => ?_⟩
    have same := h (a i) (a j)
    rw [ga,← b.apply_symm_apply (u (a i)),← b.apply_symm_apply (u (a j)),gb] at same
    simp only [Equiv.trans_apply,moduleActionMatrix]
    exact_mod_cast same
  · rintro ⟨e,h⟩
    refine ⟨a.symm.trans (e.trans b),fun i j => ?_⟩
    obtain ⟨i,rfl⟩ := a.surjective i
    obtain ⟨j,rfl⟩ := a.surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,ga,gb]
    have same := h i j
    unfold moduleActionMatrix at same
    exact_mod_cast same

theorem unrootedIso_of_moduleEquivalence [Preadditive C] [Linear k C]
    [∀ m : M, (MonoidalLeftAction.actionRight C m).Linear k]
    [∀ n : N, (MonoidalLeftAction.actionRight C n).Linear k]
    (F : ModuleEquivalence C M N) : G.UnrootedIso H := by
  let : F.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : F.toFunctor.Linear k := ModuleFunctor.linearOfAction k F.toModuleFunctor
  exact (unrootedIso_iff_action k a b X ga gb).mpr
    ⟨SimpleClass.equivOfEquivalence F.toFunctor.asEquivalence,F.moduleActionMatrix_map k X⟩

end CatLib.RootedGraph

namespace CatLib
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

/-- Relabel an ADE module graph using just the size and Coxeter number
of a prescribed diagram. -/
theorem IsADEModuleGraph.relabel {C M : Type*} [Category* C] [FusionCategory ℂ C]
    [Category* M] [Abelian M] [Linear ℂ M] [MonoidalLeftAction C M]
    {h : ℕ} {G : RootedGraph} (height : 2 < h) (shape : ∃ p, G.IsADEAt p h)
    {X : C} (graph : IsADEModuleGraph M X h)
    (size : Nat.card (SimpleClass M) = Fintype.card G.V) :
    ∃ e : SimpleClass M ≃ G.V, ∀ i j, G.adj (e i) (e j) =
      Module.finrank ℂ (j.rep ⟶ X ⊙ₗ i.rep) := by
  obtain ⟨H,e,t,adj⟩ := graph
  have same : Fintype.card H.V = Fintype.card G.V :=
    ((Nat.card_congr e).trans Nat.card_eq_fintype_card).symm.trans size
  obtain ⟨f,hf⟩ := (RootedGraph.unrootedIso_iff_card height t shape).mpr same
  exact ⟨e.trans f,fun i j => (hf _ _).trans (adj i j)⟩

end CatLib
