/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:04:48 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularEquivalence
public import CatLib.FusionCategory.Finiteness.Categorifications
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import CatLib.FusionCategory.Resize

/-! # Finite fusion rules and finite ribbon equivalence classes

Group a family by its numbered multiplication tables. On each fiber
use categorification finiteness for the common integral based ring.
Then pull back all the braidings and twists to the tensor representatives.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
§3.2, Theorem 3.11, and Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.30.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u w v

section Small
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} {I : Type w}
    {C : I → Type u} [∀ i, Category.{0} (C i)] [∀ i, FusionCategory k (C i)]
    (e : ∀ i, Fin n ≃ SimpleClass (C i))

/-- Equal numbered tables identify both categories as categorifications
of the same based ring. Use a finite cover on each fiber and take the union. -/
private theorem small_tensor_family_of_finite_tables
    (h : (Set.range fun i => categoryTable k (e i)).Finite) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  classical
  let ft (i : I) := Fintype.ofEquiv (Fin n) (e i)
  refine finite_representatives_of_finite_range (fun i => categoryTable k (e i)) h
    (fun j i => ∃ E : C j ≌ C i, E.functor.Linear k ∧ Nonempty E.functor.Monoidal) ?_
  rintro _ ⟨s,rfl⟩
  let J := {i : I // categoryTable k (e i) = categoryTable k (e s)}
  let ht := categoryTable_laws k (e s)
  have cat (j : J) : Nonempty (Categorification ht.basedRingData k (C j)) := by
    apply (categorification_iff_isomorphic k (e j) ht).mpr
    rw [j.property]
    exact ⟨Equiv.refl _,fun _ _ _ => rfl⟩
  let Q : ∀ j : J, Categorification ht.basedRingData k (C j) := fun j => (cat j).some
  obtain ⟨T,cover⟩ := Categorification.finite_family (X := fun j : J => C j) Q
  refine ⟨T,fun i => ?_⟩
  obtain ⟨j,hj,E,lin,mon,_⟩ := cover i
  exact ⟨j,hj,E,lin,mon⟩

end Small

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ} {I : Type w}
    {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, FusionCategory k (C i)]
    (e : ∀ i, Fin n ≃ SimpleClass (C i))

/-- Finitely many fusion tables give finitely many tensor representatives
in the original family. The small models are used only in the application
of categorification finiteness. -/
theorem finite_tensor_family_of_finite_tables
    (h : (Set.range fun i => categoryTable k (e i)).Finite) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, ∃ E : C j ≌ C i,
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  classical
  choose D cat fus F lin mon using fun i => FusionCategory.exists_standard_model k (C i)
  let add (i) : (F i).functor.Additive := Functor.additive_of_preserves_binary_products _
  let tensor (i) := (mon i).some
  let b (i) := (e i).trans (SimpleClass.equivOfEquivalence (F i))
  have hb : (Set.range fun i => categoryTable k (b i)).Finite := by
    simp only [b, categoryTable_of_equivalence]
    exact h
  obtain ⟨T,ht⟩ := small_tensor_family_of_finite_tables k b hb
  refine ⟨T, fun i => ?_⟩
  obtain ⟨j,hj,E,hE,⟨mE⟩⟩ := ht i
  let := (F i).inverseMonoidal
  let := Equivalence.inverseLinear (R := k) (F i)
  exact ⟨j,hj, (F j).trans (E.trans (F i).symm),
    inferInstanceAs (((F j).functor ⋙ E.functor ⋙ (F i).inverse).Linear k), ⟨inferInstance⟩⟩

variable [∀ i, BraidedCategory (C i)] (r : ∀ i, RibbonStructure (C i))

/-- A finite set of numbered fusion tables gives a finite set of actual
ribbon representatives, with no positivity assumption on the twist. -/
theorem finite_ribbon_family_of_finite_tables
    (h : (Set.range fun i => categoryTable k (e i)).Finite) :
    ∃ T : Finset I, ∀ i, ∃ j ∈ T, RibbonStructure.EquivalentOver k (r j) (r i) := by
  obtain ⟨S,cover⟩ := finite_tensor_family_of_finite_tables k e h
  exact RibbonStructure.finite_family_of_tensor_representatives k r S cover

/-- At fixed rank, finiteness up to linear braided equivalence preserving
the twist is equivalent to finiteness of the numbered fusion tables. -/
theorem finite_ribbon_quotient_iff_finite_tables :
    Finite (Quotient (RibbonStructure.familySetoid k r)) ↔
      (Set.range fun i => categoryTable k (e i)).Finite := by
  refine ⟨RibbonStructure.finite_tables_of_finite_quotient k r e,fun h => ?_⟩
  obtain ⟨T,cover⟩ := finite_ribbon_family_of_finite_tables k e r h
  exact RibbonStructure.finite_quotient_of_representatives k r T cover

end CatLib
