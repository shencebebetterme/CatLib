/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:00:05 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Identification
public import CatLib.Classification.RankFive.Izumi.Galois

/-! # Reflection models and their full Galois orbit

The conjugates of the original category and the canonical fixed-point
categories define the same tensor classes. In particular the two
independent scalar parameters remain visible after equivariantization.
-/

@[expose] public section
namespace CatLib.RankFive.Izumi
open CategoryTheory CyclicTwo CategoricalGroupAction TensorCategory
open IzumiXu IzumiXu.Action
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

local notation "T" => RankFive.table Model.izumiEquivariantization
local notation "R" => RankFour.Model.nearGroupC3Six
local notation "X" => IzumiXu.Reflection.realization

variable (σ τ : ℂ ≃+* ℂ)

/-- Comparison between the conjugate of the original realization and
the reflection equivariantization of the conjugate. -/
theorem conjugate_fixed :
    IsTensorEquivalent ℂ ((X).conjugate σ).C (Action.Fixed σ) := by
  obtain ⟨D,c,b,a,t,e,p,u⟩ := conjugate_reduction σ
  exact u.trans (equivariant_fixed σ e p).equivariantization

theorem fixed_table :
    ∃ e : Fin 5 ≃ SimpleClass (Action.Fixed σ), categoryTable ℂ e = T := by
  obtain ⟨F,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp (conjugate_fixed σ)
  exact ⟨_,(categoryTable_of_equivalence (k := ℂ) F ((X).conjugate σ).labels).trans
    ((X).conjugate σ).table_eq⟩

theorem fixed_iff :
    IsTensorEquivalent ℂ (Action.Fixed σ) (Action.Fixed τ) ↔
      IsTensorEquivalent ℂ (Galois.Space .six σ) (Galois.Space .six τ) := by
  obtain ⟨e,t⟩ := fixed_table τ
  obtain ⟨f,_⟩ := fixed_table σ
  exact (equivariantization_iff (D := Galois.Space .six σ) t).trans
    (and_iff_left ((Nat.card_congr f).symm.trans (Nat.card_fin _)))

theorem conjugate_iff :
    IsTensorEquivalent ℂ ((X).conjugate σ).C ((X).conjugate τ).C ↔
      Galois.parameter .six σ = Galois.parameter .six τ := by
  refine Iff.trans ?_ ((fixed_iff σ τ).trans Galois.tensor_iff)
  exact ⟨fun h => ((conjugate_fixed σ).symm.trans h).trans (conjugate_fixed τ),
    fun h => ((conjugate_fixed σ).trans h).trans (conjugate_fixed τ).symm⟩

/-- The five-object rule occurs precisely for inversion on the
multiplicity-six three-element near-group category. -/
theorem equivariantization_table_iff (D : Type*) [Category* D] [FusionCategory ℂ D]
    [CategoricalGroupAction Two D] [TensorGroupAction ℂ Two D] :
    (∃ e : Fin 5 ≃ SimpleClass (EquivariantObject Two D), categoryTable ℂ e = T) ↔
    ∃ f : Fin 4 ≃ SimpleClass D, categoryTable ℂ f = (R).table ∧
      ∀ i : SimpleClass D, SimpleClass.mapEquivalence (act D flip) i = fusionDualClass ℂ i := by
  refine ⟨fun ⟨_,h⟩ => recovered h,?_⟩
  rintro ⟨f,t,p⟩
  obtain ⟨σ,u⟩ := Classification.recognize .six f t
  obtain ⟨e,r⟩ := fixed_table σ
  obtain ⟨F,m,a,l⟩ := (isTensorEquivalent_iff ℂ _ _).mp (equivariant_fixed σ u p).equivariantization.symm
  exact ⟨_,(categoryTable_of_equivalence (k := ℂ) F e).trans r⟩

/-- A unique pair of Galois choices classifies every realization in
arbitrary object and morphism universes. -/
theorem exists_unique {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = T) :
    ∃! b : Bool × Bool, IsTensorEquivalent ℂ ((X).conjugate (Galois.automorphism .six b)).C C := by
  obtain ⟨b,t,u⟩ := fixed_unique h
  exact ⟨b,(conjugate_fixed _).trans t,fun c q => u c ((conjugate_fixed _).symm.trans q)⟩

end CatLib.RankFive.Izumi
