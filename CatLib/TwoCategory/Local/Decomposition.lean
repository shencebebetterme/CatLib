/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:10:51 +08:00
-/
module

public import CatLib.TwoCategory.Local.Boundary
public import CatLib.TwoCategory.Modules.Decomposition

/-! # Simple decompositions of local module objects in 2Vect

Decompose an ordinary module by its action orbits, then descend
the braiding to each orbit. The finiteness criterion records the two
remaining global requirements separately.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [MultifusionCategory k C] [BraidedCategory C]

/-- Every braided module category decomposes into simple braided modules. -/
theorem simpleDecompositions : HasSimpleDecompositions (BraidedModCat.{u,u+1} k C) :=
  hasSimpleDecompositions ModCat.hasSimpleDecompositions

/-- Exact criterion using splittings and a finite list of underlying
simple modules which support braidings. The list need only cover the
modules which admit at least one such structure. -/
theorem finiteSemisimple_iff_cover :
    FiniteSemisimple k (BraidedModCat.{u,u+1} k C) ↔
      IsCondensationComplete (BraidedModCat.{u,u+1} k C) ∧
      ∃ (n : ℕ) (D : Fin n → ModCat.{u,u+1} k C), (∀ i, SimpleObject (D i)) ∧
        (∀ M : ModCat.{u,u+1} k C, SimpleObject M → Nonempty (ModuleBraiding C M.carrier) →
          ∃ i, Nonempty (Bicategory.Equivalence (D i) M)) ∧
        ∀ i, FiniteBraidingOrbits (D i) := by
  rw [← finiteSimpleObjects_iff_representatives]
  exact ⟨fun h => ⟨h.complete.2, h.finiteSimples⟩,
    fun h => { complete := ⟨finiteSums, h.1⟩
               decomposition := simpleDecompositions
               finiteSimples := h.2 }⟩

/-- A sufficient criterion expressed entirely in terms of ordinary
module categories and the action on their possible module braidings. -/
theorem finiteSemisimple_of_splittings
    (split : IsCondensationComplete (ModCat.{u,u+1} k C))
    (fin : FiniteSimpleObjects (ModCat.{u,u+1} k C))
    (orbits : ∀ M : ModCat.{u,u+1} k C, SimpleObject M → FiniteBraidingOrbits M) :
    FiniteSemisimple k (BraidedModCat.{u,u+1} k C) where
  complete := cauchy_of_splittings split
  decomposition := simpleDecompositions
  finiteSimples := finiteSimpleObjects_of_orbits fin orbits

end CatLib.TwoCategory.TwoVect.BraidedModCat
