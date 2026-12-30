/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:44:12 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.LineatorEquivalence
public import CatLib.TensorCategory.Extension.UniqueComparison

/-!
# Equivariantization and objectwise comparison of tensor actions

If the identity has no nontrivial tensor automorphisms, a family of
monoidal isomorphisms intertwining individual group elements already
satisfies all the action axioms. No finiteness of the group is needed.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CategoricalGroupAction
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {G C D : Type*} [Group G] [Category* C] [Category* D]
    [CategoricalGroupAction G C] [CategoricalGroupAction G D]
    [MonoidalCategory C] [MonoidalCategory D] [Subsingleton (TensorIdentityAut C)]

namespace CategoricalGroupAction.Lineator
variable [MonoidalGroupAction G C] [MonoidalGroupAction G D]
    {F : C ⥤ D} [F.Monoidal] [F.IsEquivalence]

/-- The multiplication square is automatic for any choice of monoidal
lineators under the triviality hypothesis. -/
theorem coherence_of_subsingleton (u : ∀ g : G, F ⋙ act D g ≅ act C g ⋙ F)
    (m : ∀ g, (u g).hom.IsMonoidal) (g h : G) :
    successive u g h = direct u g h := by
  let := successive_monoidal u g h
  let := direct_monoidal u g h
  exact TensorIdentityAut.iso_eq_of_source _ _

end CategoricalGroupAction.Lineator

variable (k : Type*) [Field k] [Abelian C] [Abelian D] [Linear k C] [Linear k D]
    [TensorGroupAction k G C] [TensorGroupAction k G D]

/-- Pointwise monoidal isomorphisms suffice when the source has trivial
tensor identity group. -/
theorem TensorCategory.IsEquivariantlyEquivalent.of_actions
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k]
    (h : ∀ g : G, MonoidallyIsomorphic (E.functor ⋙ act D g) (act C g ⋙ E.functor)) :
    IsEquivariantlyEquivalent k G C D := by
  choose u m using h
  exact Lineator.equivariantly_equivalent u (Lineator.coherence_of_subsingleton u m) k m

/-- A pointwise intertwining tensor equivalence induces a tensor equivalence
of equivariantizations when the source has trivial tensor identity group. -/
theorem EquivariantObject.tensor_equivalent_of_actions
    (E : C ≌ D) [E.functor.Monoidal] [E.functor.Linear k]
    (h : ∀ g : G, MonoidallyIsomorphic (E.functor ⋙ act D g) (act C g ⋙ E.functor)) :
    TensorCategory.IsTensorEquivalent k (EquivariantObject G C) (EquivariantObject G D) :=
  (TensorCategory.IsEquivariantlyEquivalent.of_actions k E h).equivariantization

end CatLib
