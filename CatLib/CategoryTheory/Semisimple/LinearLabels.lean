/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:46:00 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.LinearEquivalence
public import CatLib.CategoryTheory.Semisimple.GradedEquivalence
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Linear equivalences with prescribed simple labels

A common numbering of the simples in two split semisimple categories
matches their underlying linear categories. Two linear equivalences
inducing the same bijection are naturally isomorphic.
-/

@[expose] public section
noncomputable section
namespace CatLib.SimpleClass
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
universe w

/-- A split semisimple category admits a graded linear model with the
given simple labels. No finiteness of the label set is needed. -/
theorem exists_graded_equivalence {k I : Type w} [Field k]
    {C : Type*} [Category* C] [Abelian C] [Linear k C]
    (v : I ≃ SimpleClass C) (s : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X) :
    ∃ E : C ≌ GradedVec k I, E.functor.Linear k ∧
      Nonempty (∀ i, E.functor.obj (v i).rep ≅ GradedVec.line k i) := by
  let := LocallyFinite.of_split_semisimple k s ss
  let := LocallyFinite.locallySmall.{w} k C
  obtain ⟨B,_,_,_,F,l⟩ := Linear.resize.{w} k C
  let : F.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : F.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let b := v.trans (SimpleClass.equivOfEquivalence F.symm)
  have sp := s.of_equivalence F
  have t := isFiniteSemisimple_of_equivalence F ss
  let := LocallyFinite.of_split_semisimple k sp t
  let G := gradedEquivalence b sp t
  let : G.functor.Linear k := inferInstanceAs ((multiplicities (k := k) b).Linear k)
  refine ⟨F.symm.trans G, inferInstanceAs ((F.inverse ⋙ G.functor).Linear k), ⟨?_⟩⟩
  intro i
  exact G.functor.mapIso (mapRepIso F.inverse (v i)).symm ≪≫ multiplicitiesRepIso b sp i

/-- A common numbering of the simple objects gives a linear equivalence
carrying the indicated labels. All four category universes are independent. -/
theorem linear_of_numberings {k : Type w} [Field k] {I : Type*} [Small.{w} I]
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [Linear k C] [Linear k D]
    (v : I ≃ SimpleClass C) (a : I ≃ SimpleClass D)
    (s : IsSplit k C) (t : IsSplit k D)
    (ss : ∀ X : C, IsFiniteSemisimple X) (tt : ∀ X : D, IsFiniteSemisimple X) :
    ∃ E : C ≌ D, E.functor.Linear k ∧
      Nonempty (∀ i, (a i).rep ≅ E.functor.obj (v i).rep) := by
  let r := (equivShrink.{w} I).symm
  obtain ⟨A,_,⟨h⟩⟩ := exists_graded_equivalence (r.trans v) s ss
  obtain ⟨B,_,⟨g⟩⟩ := exists_graded_equivalence (r.trans a) t tt
  refine ⟨A.trans B.symm, inferInstanceAs ((A.functor ⋙ B.inverse).Linear k), ⟨?_⟩⟩
  intro i
  let j := r.symm i
  rw [← r.apply_symm_apply i]
  exact B.unitIso.app _ ≪≫ B.inverse.mapIso (g j ≪≫ (h j).symm)

/-- Agreement on simple classes determines a linear equivalence up to
ordinary natural isomorphism. -/
def isoOfLabels {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    (s : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
    (E F : C ≌ D) [E.functor.Linear k] [F.functor.Linear k]
    (h : equivOfEquivalence E = equivOfEquivalence F) : E.functor ≅ F.functor := by
  let := E.functor.additive_of_preserves_binary_products
  let := F.functor.additive_of_preserves_binary_products
  exact Semisimple.isoOfSimpleComponents k s ss E.functor F.functor fun i =>
    (mapRepIso E.functor i).symm ≪≫ eqToIso (congrArg rep (Equiv.ext_iff.mp h i)) ≪≫
      mapRepIso F.functor i

end CatLib.SimpleClass
