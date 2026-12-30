/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:48:31 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.MonoidalInverse
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.CategoryTheory.Monoidal.Isomorphic

/-!
# Equivariant tensor equivalences

The action comparison of a tensor equivalence consists of monoidal
lineators satisfying both the unit and multiplication squares. Record
that compatibility using the existing module equivalence over the
discrete monoidal category of the acting group.
-/

@[expose] public section
namespace CatLib.TensorCategory
open CategoryTheory MonoidalCategory CategoricalGroupAction EquivariantObject
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

/-- A linear tensor equivalence with coherent monoidal action comparisons. -/
def IsEquivariantlyEquivalent (k G : Type*) [Field k] [Group G]
    (C : Type*) [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    (D : Type*) [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [CategoricalGroupAction G D] [TensorGroupAction k G D] : Prop :=
  ∃ (J : ModuleEquivalence (Discrete G) C D) (_ : J.toFunctor.Monoidal),
    J.toFunctor.Additive ∧ J.toFunctor.Linear k ∧
      ∀ g : G, (lineatorIso J.toFunctor g).hom.IsMonoidal

namespace IsEquivariantlyEquivalent
variable {k G : Type*} [Field k] [Group G] {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D] [CategoricalGroupAction G E]

section Linear
variable [Preadditive C] [Preadditive D] [Preadditive E]
    [Linear k C] [Linear k D] [Linear k E] [TensorGroupAction k G C]
    [TensorGroupAction k G D] [TensorGroupAction k G E]

variable (k G C) in
theorem refl : IsEquivariantlyEquivalent k G C C :=
  ⟨ModuleEquivalence.refl (Discrete G) C, inferInstanceAs (𝟭 C).Monoidal,
    inferInstanceAs (𝟭 C).Additive, inferInstanceAs ((𝟭 C).Linear k), id_lineator_monoidal C⟩

theorem symm (h : IsEquivariantlyEquivalent k G C D) :
    IsEquivariantlyEquivalent k G D C := by
  obtain ⟨J,m,a,l,p⟩ := h
  let e := J.toFunctor.asEquivalence
  let : e.functor.Monoidal := m
  let : e.functor.Additive := a
  let : e.functor.Linear k := l
  exact ⟨J.inverse, e.inverseMonoidal, e.inverse_additive, (inferInstance : e.inverse.Linear k),
    fun g => inverse_lineator_monoidal J g (p g)⟩

theorem trans (h : IsEquivariantlyEquivalent k G C D)
    (h' : IsEquivariantlyEquivalent k G D E) : IsEquivariantlyEquivalent k G C E := by
  obtain ⟨J,m,a,l,p⟩ := h
  obtain ⟨K,n,b,t,q⟩ := h'
  exact ⟨J.trans K, inferInstanceAs (J.toFunctor ⋙ K.toFunctor).Monoidal,
    inferInstanceAs (J.toFunctor ⋙ K.toFunctor).Additive,
    inferInstanceAs ((J.toFunctor ⋙ K.toFunctor).Linear k),
    fun g => lineatorIso_comp_monoidal J.toModuleFunctor K.toModuleFunctor g (p g) (q g)⟩

/-- Forgetting the group comparisons leaves a tensor equivalence. -/
theorem forget (h : IsEquivariantlyEquivalent k G C D) : IsTensorEquivalent k C D := by
  obtain ⟨J,m,a,l,_⟩ := h
  exact ⟨J.toFunctor, m, IsFaithfulExactLinear.of_isEquivalence _, inferInstance⟩

/-- In particular a single equivalence intertwines every element of the group. -/
theorem actions (h : IsEquivariantlyEquivalent k G C D) :
    ∃ (E : C ≌ D) (_ : E.functor.Monoidal), E.functor.Linear k ∧
      ∀ g : G, MonoidallyIsomorphic (E.functor ⋙ act D g) (act C g ⋙ E.functor) := by
  obtain ⟨J,m,_,l,p⟩ := h
  exact ⟨J.toFunctor.asEquivalence,m,l,fun g => ⟨lineatorIso J.toFunctor g,p g⟩⟩

end Linear

variable [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [TensorGroupAction k G C] [TensorGroupAction k G D]

/-- A compatible tensor equivalence induces a tensor equivalence on
equivariant objects. -/
theorem equivariantization (h : IsEquivariantlyEquivalent k G C D) :
    IsTensorEquivalent k (EquivariantObject G C) (EquivariantObject G D) := by
  obtain ⟨J,m,a,l,p⟩ := h
  let K := mapFunctor J.toModuleFunctor
  let : K.Monoidal := mapFunctorMonoidal J.toModuleFunctor p
  let : K.IsEquivalence := inferInstanceAs (mapEquivalence J).functor.IsEquivalence
  let : K.Linear k := inferInstanceAs ((mapFunctor J.toModuleFunctor).Linear k)
  let : K.Additive := inferInstanceAs (mapFunctor J.toModuleFunctor).Additive
  exact ⟨K,inferInstance,IsFaithfulExactLinear.of_isEquivalence _,inferInstance⟩

end IsEquivariantlyEquivalent
end CatLib.TensorCategory
