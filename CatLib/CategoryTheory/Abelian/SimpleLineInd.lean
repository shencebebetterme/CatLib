/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:21:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SimpleLineCovers
public import CatLib.CategoryTheory.Abelian.InjectiveEnvelope
public import Mathlib.CategoryTheory.Abelian.FreydMitchell
public import Mathlib.CategoryTheory.Generator.Indization
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-! # Simple-line functors on locally finite categories

EGNO 1.9.15. Embed the opposite of a small model in its ind-completion.
Injective envelopes there give projective covers in the opposite ambient
category. Taking their coproduct there amounts to using a product of
injectives. On each simple only one coordinate can contribute.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Opposite

universe u
namespace RestrictedHom

/-- Injective envelopes give essential projective epimorphisms after dualizing. -/
theorem cover_op {D : Type*} [Category* D] [Abelian D] [IsGrothendieckAbelian.{u} D]
    (X : Dᵒᵖ) : ∃ (P : Dᵒᵖ) (p : P ⟶ X), Projective P ∧ IsEssentialEpi p := by
  obtain ⟨I,i,hi,mi,ess⟩ := exists_injective_envelope X.unop
  refine ⟨op I,i.op,inferInstance,inferInstance,?_⟩
  intro T f hf
  have : Mono (i ≫ f.unop) := inferInstanceAs (Mono (f ≫ i.op).unop)
  have := ess T.unop f.unop this
  exact inferInstanceAs (Epi f.unop.op)

variable (A : Type u) [SmallCategory A] [Abelian A]

/-- The dual Yoneda embedding preserves simples since the original
representable objects separate the ind-category. -/
theorem simple_ind (S : A) [Simple S] :
    Simple ((Ind.yoneda (C := Aᵒᵖ)).rightOp.obj S) := by
  let J := (Ind.yoneda (C := Aᵒᵖ)).rightOp
  have : PreservesFiniteLimits J := preservesFiniteLimits_rightOp _
  have := J.additive_of_preserves_binary_products
  apply simple_obj J _ S
  intro X Y f g h
  apply Quiver.Hom.unop_inj
  apply Ind.isSeparating_range_yoneda
  rintro _ ⟨U⟩ a
  exact congrArg Quiver.Hom.unop (h _ ⟨U.unop⟩ a.op)

end RestrictedHom

/-- For a length category it suffices that simple endomorphism spaces
are finite-dimensional. Splitting is unnecessary for reconstruction. -/
theorem exists_endSpace_functor (k : Type*) [Field k] (C : Type*) [Category* C]
    [Abelian C] [Linear k C] [EssentiallySmall.{u} C]
    (fd : ∀ X : C, [Simple X] → FiniteDimensional k (X ⟶ X))
    (length : ∀ X : C, HasFiniteLength X) :
    ∃ F : C ⥤ ModuleCat.{u} k, F.Additive ∧ F.Linear k ∧ F.Faithful ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      (∀ X, FiniteDimensional k (F.obj X)) ∧
      ∀ X : C, [Simple X] → Nonempty ((X ⟶ X) ≃ₗ[k] F.obj X) := by
  let A := SmallModel.{u} C
  let e : C ≌ A := equivSmallModel.{u} C
  let : Preadditive A := Preadditive.ofFullyFaithful e.fullyFaithfulInverse
  let : HasFiniteProducts A := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence e.inverse⟩
  let : Abelian A := abelianOfEquivalence e.inverse
  let J := (Ind.yoneda (C := Aᵒᵖ)).rightOp
  have : PreservesFiniteLimits J := preservesFiniteLimits_rightOp _
  have : PreservesFiniteColimits J := preservesFiniteColimits_rightOp _
  have : (e.functor ⋙ J).Additive := (e.functor ⋙ J).additive_of_preserves_binary_products
  have sim : ∀ S : C, [Simple S] → Simple ((e.functor ⋙ J).obj S) := by
    intro S s
    have := simple_obj e.functor S
    exact RestrictedHom.simple_ind A _
  obtain ⟨F,add,lin,left,right,val⟩ := RestrictedHom.exists_endFunctor (k := k)
    (e.functor ⋙ J) sim (fun S _ => RestrictedHom.cover_op.{u} _)
  have fin (S : C) [Simple S] : FiniteDimensional k (F.obj S) := by
    have := fd S
    exact Module.Finite.equiv (val S).some
  have nz (S : C) [Simple S] : Nontrivial (F.obj S) :=
    ⟨⟨_, _, (val S).some.injective.ne (id_nonzero S)⟩⟩
  exact ⟨F,add,lin,SimpleLine.faithful_of_simple F nz length,left,right,
    fun X => SimpleLine.finite_of_simple F fin (length X),val⟩

/-- The exact k-linear functor used by Takeuchi's theorem. Splitness and
finite length suffice. Neither enough projectives nor finitely many simple
classes in the original category is required. -/
theorem exists_simpleLine_functor (k : Type*) [Field k] (C : Type*) [Category* C]
    [Abelian C] [Linear k C] [EssentiallySmall.{u} C] (split : IsSplit k C)
    (length : ∀ X : C, HasFiniteLength X) :
    ∃ F : C ⥤ ModuleCat.{u} k, F.Additive ∧ F.Linear k ∧ F.Faithful ∧
      PreservesFiniteLimits F ∧ PreservesFiniteColimits F ∧
      (∀ X, FiniteDimensional k (F.obj X)) ∧
      ∀ X : C, [Simple X] → Module.finrank k (F.obj X) = 1 := by
  have dim := RestrictedHom.finrank_end_of_split split
  obtain ⟨F,add,lin,faith,left,right,fd,val⟩ := exists_endSpace_functor.{u} k C
    (fun S _ => Module.finite_of_finrank_eq_succ (dim S)) length
  exact ⟨F,add,lin,faith,left,right,fd,fun S _ => (val S).some.finrank_eq.symm.trans (dim S)⟩

end CatLib
