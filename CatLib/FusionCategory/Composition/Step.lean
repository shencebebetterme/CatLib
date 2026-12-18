/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:11:30 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Transport
public import CatLib.FusionCategory.Composition.Strip

/-! # Simple factors and the labelled reductions of nondegenerate braided categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

universe u

/-- A finite simple group with its type of elements in the scalar universe. -/
structure SimpleFactor where
  carrier : Type u
  [group : Group carrier]
  [finite : Fintype carrier]
  [simple : IsSimpleGroup carrier]

attribute [instance] SimpleFactor.group SimpleFactor.finite SimpleFactor.simple

def groupIso : Setoid SimpleFactor.{u} where
  r G L := Nonempty (G.carrier ≃* L.carrier)
  iseqv := ⟨fun _ => ⟨.refl _⟩,fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

abbrev Factor := Quotient groupIso.{u}

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Witt.Model k} {a : Factor.{u}}
    {G L : Type u} [Group G] [Fintype G] [IsSimpleGroup G]
    [Group L] [Fintype L] [IsSimpleGroup L]

def factor (H : Type u) [Group H] [Fintype H] [IsSimpleGroup H] : Factor.{u} :=
  Quotient.mk groupIso { carrier := H }

theorem factor_eq : factor G = factor L ↔ Nonempty (G ≃* L) :=
  ⟨Quotient.exact,fun e => by apply Quotient.sound; exact e⟩

/-- One step removes the regular algebra of a copy of Rep(G). Only
the local modules, the neutral part of de-equivariantization, remain. -/
inductive Step : Witt.Model k → Factor.{u} → Witt.Model k → Prop where
  | rep {X Y : Witt.Model k} {H : Type u} [Group H] [Fintype H] [IsSimpleGroup H]
      (j : LinearBraidedEmbedding k (FDRep k H) X.C)
      (e : LinearBraidedEquivalence k (reduce j).C Y.C) : Step X (factor H) Y

theorem Step.transfer (s : Step X a Y) (e : LinearBraidedEquivalence k X.C Z.C) :
    Step Z a Y := by
  cases s with
  | rep j f => exact .rep (post j e) ((transport j e).symm.trans f)

theorem equivalent (e : LinearBraidedEquivalence k X.C Y.C) (c : Factor.{u}) (W : Witt.Model k) :
    Step X c W ↔ Step Y c W :=
  ⟨fun h => h.transfer e,fun h => h.transfer e.symm⟩

theorem terminal (dim : fusionGlobalFPDim (C := X.C) k = 1) :
    ∀ c W, ¬ Step X c W := by
  rintro c W ⟨j,e⟩
  let := SimpleClass.fintype k X.C
  have lt := ClosedSimpleClasses.strictMono_fpDim (bot_lt_iff_ne_bot.mpr (image_atom j).1)
  have big := lt.trans_le (ClosedSimpleClasses.strictMono_fpDim.monotone le_top)
  rw [ClosedSimpleClasses.bottom_eq_trivial,ClosedSimpleClasses.fpDim_trivial,
    ClosedSimpleClasses.fpDim_top,dim] at big
  exact big.false

end CatLib.FusionSeries
