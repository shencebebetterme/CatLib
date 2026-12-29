/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:02:40 +08:00
-/
module

public import CatLib.Classification.FiniteRepresentatives
public import CatLib.FusionCategory.Finiteness.PointedRank
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.Finiteness.BraidedClasses

/-! # From tensor representatives to ribbon representatives

The pullback of a braiding and a ribbon twist along a linear tensor
equivalence is a choice on its source. There are only finitely many
such choices on a fixed fusion category over an algebraically closed
field. Selecting one original member for each choice keeps all extra
properties of the input family, in particular modularity.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular
categories*, §3.2, Theorem 3.11, and Etingof, Nikshych and Ostrik, *On fusion categories*.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u v w

namespace RibbonStructure
variable (k : Type*) [Field k] {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, FusionCategory k (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i))

/-- Refine a finite list of tensor representatives to a finite list
of ribbon representatives, still drawn from the given family. -/
theorem finite_family_of_tensor_representatives [IsAlgClosed k] (T : Finset I)
    (cover : ∀ i, ∃ j ∈ T, ∃ F : C j ≌ C i, F.functor.Linear k ∧ Nonempty F.functor.Monoidal) :
    ∃ S : Finset I, ∀ i, ∃ j ∈ S, EquivalentOver k (r j) (r i) := by
  classical
  let A := Σ j : T, RibbonChoices (C j)
  let : ∀ j : T, Finite (RibbonChoices (C j)) := fun _ => finite_ribbonChoices k _
  have : Finite A := inferInstanceAs (Finite (Σ j : T, RibbonChoices (C j)))
  let R (a : A) (i : I) : Prop := letI := a.2.1; EquivalentOver k a.2.2 (r i)
  have hall (i : I) : ∃ a, R a i := by
    obtain ⟨j,hj,F,lin,⟨mon⟩⟩ := cover i
    obtain ⟨b,⟨br⟩,tw⟩ := exists_ribbonChoices (r i) F.functor
    let := b.1
    let G : LinearBraidedEquivalence k (C j) (C i) :=
      { equiv := F
        braided := br
        linear := lin
        additive := Functor.additive_of_preserves_binary_products F.functor }
    exact ⟨⟨⟨j,hj⟩,b⟩,G,tw⟩
  refine finite_representatives_of_finite_cover R _ hall ?_
  intro a j i h g
  let := a.2.1
  exact EquivalentOver.trans (EquivalentOver.symm h) g

/-- A finite list of ribbon representatives gives finiteness of the
quotient of the original index type by ribbon equivalence. -/
theorem finite_quotient_of_representatives (T : Finset I)
    (h : ∀ i, ∃ j ∈ T, EquivalentOver k (r j) (r i)) :
    Finite (Quotient (familySetoid k r)) :=
  CatLib.finite_quotient_of_representatives (familySetoid k r) T h

/-- Conversely, finitely many ribbon classes give finitely many numbered
fusion tables. For each class the only freedom is permuting the `n` labels. -/
theorem finite_tables_of_finite_quotient {n : ℕ} (e : ∀ i, Fin n ≃ SimpleClass (C i))
    (h : Finite (Quotient (familySetoid k r))) :
    (Set.range fun i => categoryTable k (e i)).Finite := by
  let Q := Quotient (familySetoid k r)
  let T : Q × Equiv.Perm (Fin n) → FusionTable n :=
    fun a => categoryTable k (a.2.trans (e a.1.out))
  apply (Set.finite_range T).subset
  rintro _ ⟨i,rfl⟩
  let q : Q := Quotient.mk (familySetoid k r) i
  have eq : EquivalentOver k (r q.out) (r i) := Quotient.exact (Quotient.out_eq q)
  obtain ⟨F,_⟩ := eq
  let f := SimpleClass.equivOfEquivalence F.equiv
  let p := (e i).trans (f.symm.trans (e q.out).symm)
  have hp : (p.trans (e q.out)).trans (SimpleClass.equivOfEquivalence F.equiv) = e i := by
    ext
    simp [p,f]
  refine ⟨(q,p),?_⟩
  change categoryTable k (p.trans (e q.out)) = categoryTable k (e i)
  rw [← categoryTable_of_equivalence (k := k) F.equiv,hp]

end RibbonStructure
end CatLib
