/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:25:22 +08:00
-/
module

public import CatLib.CategoryTheory.SimpleClass.Pi
public import CatLib.TwoCategory.TwoVect.Rank
public import CatLib.TwoCategory.TwoVect.Evaluation
public import CatLib.CategoryTheory.Semisimple.FunctorEquivalence

/-! # Comparing ranks in arbitrary universes

Extend a matching of simple classes to a linear functor using evaluation
on simples. The rank computation for powers uses the general disjoint
union description of simple classes of a product.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory Limits MonoidalCategory
universe u v w

/-- A bijection of simple classes gives an equivalence of split 2-vector spaces
without imposing any relation between the universes of spaces and scalars. -/
theorem equivalent_of_simpleEquiv {k : Type w} [Field k] (A B : TwoVect.{v,u} k)
    (sa : IsSplit k A) (sb : IsSplit k B) (e : SimpleClass A ≃ SimpleClass B) :
    Nonempty (Bicategory.Equivalence A B) := by
  obtain ⟨F, hF⟩ := exists_on_simples sa (Y := B) (fun i => (e i).rep)
  let := SimpleClass.isEquivalence_of_simpleEquiv F.obj e
    (fun i => Classical.choice (hF i)) sb A.semisimple B.semisimple
  let : F.obj.asEquivalence.functor.Additive := inferInstanceAs F.obj.Additive
  let : F.obj.asEquivalence.functor.Linear k := inferInstanceAs (F.obj.Linear k)
  exact ⟨ofEquivalence F.obj.asEquivalence⟩

/-- Equal ranks classify finite semisimple linear categories over an
algebraically closed field in any object and hom universes. -/
theorem equivalent_of_rank_eq {k : Type w} [Field k] [IsAlgClosed k] (A B : TwoVect.{v,u} k)
    (h : rank A = rank B) : Nonempty (Bicategory.Equivalence A B) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := A)
  let := FiniteAbelianCategory.finite_simples (k := k) (C := B)
  let := Fintype.ofFinite (SimpleClass A)
  let := Fintype.ofFinite (SimpleClass B)
  refine equivalent_of_simpleEquiv A B (split_of_isAlgClosed A k) (split_of_isAlgClosed B k)
    (Fintype.equivOfCardEq ?_)
  simpa only [rank, Nat.card_eq_fintype_card] using h

/-- A product of n copies of a rank-one fusion category has n simple classes. -/
theorem card_simpleClass_fin (k : Type w) [Field k] (C : Type u) [Category.{v} C]
    [FusionCategory k C] [Subsingleton (SimpleClass C)] (n : ℕ)
    [HasZeroMorphisms (Fin n → C)] : Nat.card (SimpleClass (Fin n → C)) = n := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have h : Nat.card (SimpleClass C) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨SimpleClass.of (𝟙_ C)⟩⟩
  rw [SimpleClass.card_pi (fun _ : Fin n => C)]
  simp [h]

end CatLib.TwoCategory.TwoVect
