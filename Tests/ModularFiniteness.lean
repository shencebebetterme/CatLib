import CatLib.FusionCategory.Finiteness.ModularEquivalence

/-! # Clients of ribbon classification up to equivalence -/

open CategoryTheory CatLib
universe u

variable {I : Type*} {C : I → Type u} [∀ i, Category.{0} (C i)]
    [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (r : ∀ i, RibbonStructure (C i)) {n : ℕ} (e : ∀ i, Fin n ≃ SimpleClass (C i))

example {i j : I} (h : RibbonStructure.EquivalentOver ℂ (r i) (r j)) :
    ∃ F : LinearBraidedEquivalence ℂ (C j) (C i), ∀ X,
      F.equiv.functor.map ((r j).θ.hom.app X) = (r i).θ.hom.app (F.equiv.functor.obj X) :=
  h.symm

example (T : Finset I)
    (cover : ∀ i, ∃ j ∈ T, ∃ F : C j ≌ C i, F.functor.Linear ℂ ∧ Nonempty F.functor.Monoidal) :
    Finite (Quotient (RibbonStructure.familySetoid ℂ r)) := by
  obtain ⟨S,hS⟩ := RibbonStructure.finite_family_of_tensor_representatives ℂ r T cover
  exact RibbonStructure.finite_quotient_of_representatives ℂ r S hS

example (h : Finite (Quotient (RibbonStructure.familySetoid ℂ r))) :
    (Set.range fun i => categoryTable ℂ (e i)).Finite :=
  RibbonStructure.finite_tables_of_finite_quotient ℂ r e h

#print axioms RibbonStructure.EquivalentOver.symm
#print axioms RibbonStructure.finite_family_of_tensor_representatives
#print axioms RibbonStructure.finite_tables_of_finite_quotient
