/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:07:40 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Grothendieck.TableLabels
public import CatLib.TensorCategory.Equivariantization.InductionGram
public import CatLib.GroupTheory.CyclicTwo

/-! # Inversion is forced on the three lines of the quotient -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

local notation "R" => RankFour.Model.nearGroupC3Six

private theorem permutation (p : Equiv.Perm (Fin 4))
    (diag : ∀ i, (R).table (p i) (p i) (p i) = (R).table i i i) :
    (∀ i, p i = i) ∨ (∀ i, p i = (R).dual i) := by
  have h0 : p 0 = 0 :=
    (by decide : ∀ i, (R).table i i i = (R).table 0 0 0 → i = 0) _ (diag _)
  have h1 : p 1 = 1 :=
    (by decide : ∀ i, (R).table i i i = (R).table 1 1 1 → i = 1) _ (diag _)
  have h2 : p 2 = 2 ∨ p 2 = 3 :=
    (by decide : ∀ i, (R).table i i i = (R).table 2 2 2 → i = 2 ∨ i = 3) _ (diag _)
  have h3 : p 3 = 2 ∨ p 3 = 3 :=
    (by decide : ∀ i, (R).table i i i = (R).table 3 3 3 → i = 2 ∨ i = 3) _ (diag _)
  rcases h2 with a|a <;> rcases h3 with b|b
  · exact False.elim (by have := p.injective (a.trans b.symm); contradiction)
  · left; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact a | exact b
  · right; intro i; fin_cases i <;> first | exact h0 | exact h1 | exact a | exact b
  · exact False.elim (by have := p.injective (a.trans b.symm); contradiction)

variable {D : Type*} [Category* D] [FusionCategory ℂ D] [CategoricalGroupAction Two D]
    [TensorGroupAction ℂ Two D] {f : Fin 4 ≃ SimpleClass D} (hf : categoryTable ℂ f = (R).table)
include hf

theorem acts_by_dual (five : Nat.card (SimpleClass (EquivariantObject Two D)) = 5)
    (i : SimpleClass D) :
    SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i := by
  let t := SimpleClass.equivOfEquivalence (CategoricalGroupAction.equivalence D flip)
  let p := (f.trans t).trans f.symm
  have q (j : Fin 4) : f (p j) = t (f j) := f.apply_symm_apply _
  let : (act D flip).asEquivalence.functor.Additive := inferInstanceAs (act D flip).Additive
  let : (act D flip).asEquivalence.functor.Monoidal := inferInstanceAs (act D flip).Monoidal
  let : (act D flip).asEquivalence.functor.Linear ℂ := inferInstanceAs ((act D flip).Linear ℂ)
  have g : categoryTable ℂ (f.trans t) = (R).table :=
    (categoryTable_of_equivalence (k := ℂ) (act D flip).asEquivalence f).trans hf
  have diag (j : Fin 4) : (R).table (p j) (p j) (p j) = (R).table j j j := by
    rw [← hf]
    change fusionMultiplicity ℂ (f (p j)).rep (f (p j)).rep (f (p j)).rep = _
    rw [q]
    exact congrFun (congrFun (congrFun (g.trans hf.symm) j) j) j
  rcases permutation p diag with fixed|dual
  · have small : Fintype.card Two ≤ 3 := by decide +kernel
    have k := EquivariantObject.rank_eq_of_fixes_simples ℂ (C := D) small (by
      intro g l
      rcases CyclicTwo.cases g with rfl|rfl
      · exact ⟨(oneIso Two D).app _⟩
      · obtain ⟨j,rfl⟩ := f.surjective l
        exact ⟨(SimpleClass.mapRepIso (act D flip) _).symm ≪≫
          eqToIso (congrArg SimpleClass.rep ((q j).symm.trans (congrArg f (fixed j))))⟩)
    rw [five,← Nat.card_congr f,Nat.card_fin,(by decide +kernel : Fintype.card Two = 2)] at k
    contradiction
  · obtain ⟨j,rfl⟩ := f.surjective i
    exact (q j).symm.trans ((congrArg f (dual j)).trans
      (((R).table_laws.simple_labels ℂ f hf).2 j))

end CatLib.RankFive.Izumi
