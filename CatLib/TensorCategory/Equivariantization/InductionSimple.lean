/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:18:14 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Equivariantization.Orbit
import CatLib.CategoryTheory.Semisimple.SimpleFamilies
import CatLib.TensorCategory.Semisimple.SemisimpleDuality

/-! # Endomorphisms of an induced simple object

For a finite tensor action on a fusion category, adjunction computes
the dimension of the endomorphism space as the order of the stabilizer.
-/

@[expose] public section
namespace CatLib.EquivariantObject

open CategoryTheory Limits CategoricalGroupAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k G : Type*) [Field k] [IsAlgClosed k] [Group G] [Fintype G]
  {C : Type*} [Category* C] [FusionCategory k C] [CategoricalGroupAction G C]
  [TensorGroupAction k G C] (X : C) [Simple X]

theorem end_finrank_induction :
    Module.finrank k ((induction G C).obj X ⟶ (induction G C).obj X) =
      Nat.card (simpleStabilizer G X) := by
  classical
  let (g : G) : Simple (orbit G X g) := simple_obj (act C g) X
  refine (FusionCenter.adjointHomLinearEquiv k (coinductionAdjunction G C)
    ((induction G C).obj X) X).finrank_eq.trans ?_
  change Module.finrank k (⨁ orbit G X ⟶ X) = _
  rw [Semisimple.finrank_biproduct_hom,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext g
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_simpleStabilizer_iff]
  exact ⟨fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ => ⟨i.symm⟩⟩

theorem simple_induction_of_free [NeZero (Fintype.card G : k)]
    (h : simpleStabilizer G X = ⊥) :
    Simple ((induction G C).obj X) := by
  apply (IsMultifusionCategory.semisimple (k := k) _).simple_of_end_finrank_one k
  rw [end_finrank_induction,h]
  simp

theorem simple_induction_of_moves [NeZero (Fintype.card G : k)]
    (free : ∀ g : G, Nonempty ((act C g).obj X ≅ X) → g = 1) :
    Simple ((induction G C).obj X) := by
  apply simple_induction_of_free k
  apply eq_bot_iff.mpr
  intro g hg
  exact free g ((mem_simpleStabilizer_iff _ _ _).mp hg)

end CatLib.EquivariantObject
