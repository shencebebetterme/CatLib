/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:59:57 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Coherence
public import CatLib.TensorCategory.Equivariantization.Abelian
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # Equivariantization by the trivial group

The coherence axioms determine the action of the identity on every
equivariant object. If the group is trivial, this gives a unique
equivariant structure and every morphism respects it.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory CategoricalGroupAction Limits
set_option backward.isDefEq.respectTransparency false

variable (G : Type*) [Group G] [Subsingleton G] (C : Type*) [Category* C]
    [CategoricalGroupAction G C]

/-- For an action of a trivial group, the forgetful functor is an equivalence. -/
theorem forget_isEquivalence_of_subsingleton : (forget G C).IsEquivalence where
  full := ⟨fun {X Y} f => ⟨⟨f, fun g => by
    rw [Subsingleton.elim g 1, X.u_one, Y.u_one]
    exact ((oneIso G C).hom.naturality f).symm⟩,rfl⟩⟩
  essSurj := ⟨fun X => by
    let v (g : G) : (act C g).obj X ≅ X :=
      eqToIso (congrArg (fun z => (act C z).obj X) (Subsingleton.elim g 1)) ≪≫
        (oneIso G C).app X
    have unit : (v 1).hom = (oneIso G C).hom.app X := Category.id_comp _
    refine ⟨⟨X,v,?_⟩,⟨Iso.refl X⟩⟩
    intro g h
    have e : h = 1 := Subsingleton.elim _ _
    subst h
    rw [unit, map_oneIso, Category.assoc,
      CategoricalGroupAction.eqToHom_comp (mul_one g) (fun z => (v z).hom)]⟩

variable (k : Type*) [CommSemiring k] [Preadditive C] [HasBinaryProducts C] [Linear k C]
    [∀ g : G, (act C g).Linear k] [MonoidalCategory C] [MonoidalGroupAction G C]
    [BraidedCategory C] [IsBraidedGroupAction G C]

/-- Equipped with its original tensor comparisons, forgetting equivariance
is a linear braided equivalence for a trivial acting group. -/
def trivialGroupEquivalence : LinearBraidedEquivalence k (EquivariantObject G C) C := by
  have := forget_isEquivalence_of_subsingleton G C
  exact { equiv := (forget G C).asEquivalence
          braided := inferInstanceAs (forget G C).Braided
          additive := inferInstanceAs (forget G C).Additive
          linear := inferInstanceAs ((forget G C).Linear k) }

end CatLib.EquivariantObject
