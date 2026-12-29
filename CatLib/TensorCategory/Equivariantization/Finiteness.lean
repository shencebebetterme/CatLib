/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:12:47 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Adjunction
public import CatLib.CategoryTheory.Abelian.ProjectiveGeneratorCriterion
public import CatLib.CategoryTheory.Abelian.FiniteLength
public import CatLib.CategoryTheory.Linear.EndAlgebraEquivalence
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Finite abelian equivariantizations

For a linear action of a finite group, both reciprocity isomorphisms are
linear. Induction takes a projective generator to a projective generator.
Consequently `Cᴳ` is finite abelian whenever `C` is, even in characteristics
dividing the group order.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory Limits CategoricalGroupAction

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- For any group, the faithful exact forgetful functor detects finite length
and embeds each equivariant Hom space into a finite-dimensional space. -/
theorem locallyFiniteOfAction (k G C : Type*) [Field k] [Group G] [Category* C]
    [CategoricalGroupAction G C] [Abelian C] [Linear k C] [LocallyFinite k C]
    [∀ g : G, (act C g).Linear k] :
    LocallyFinite k (EquivariantObject G C) :=
  LocallyFinite.of_faithful_exact k (forget G C)

variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C] [Abelian C]

section Induction
variable [Finite G]

instance : (induction G C).Additive where
  map_add {X Y} f p := by
    apply Hom.ext
    rw [add_hom, induction_map_hom, induction_map_hom, induction_map_hom]
    apply biproduct.hom_ext'
    intro i
    rw [Preadditive.comp_add, biproduct.ι_map, biproduct.ι_map, biproduct.ι_map,
      Functor.map_add, Preadditive.add_comp]

variable (k : Type*) [Field k] [Linear k C] [∀ g : G, (act C g).Linear k]

instance : (induction G C).Linear k where
  map_smul f r := by
    apply Hom.ext
    rw [smul_hom, induction_map_hom, induction_map_hom]
    apply biproduct.hom_ext'
    intro i
    rw [Linear.comp_smul, biproduct.ι_map, biproduct.ι_map, Functor.map_smul, Linear.smul_comp]

/-- Frobenius reciprocity gives `dim Hom(Ind X,S) = dim Hom(X,U S)`. -/
theorem induction_hom_finrank (X : C) (S : EquivariantObject G C) :
    Module.finrank k ((induction G C).obj X ⟶ S) = Module.finrank k (X ⟶ S.obj) :=
  (LinearAdjunction.homEquiv k (inductionAdjunction G C) X S).finrank_eq.symm

/-- The dual multiplicity formula `dim Hom(S,Ind X) = dim Hom(U S,X)`. -/
theorem hom_induction_finrank (S : EquivariantObject G C) (X : C) :
    Module.finrank k (S ⟶ (induction G C).obj X) = Module.finrank k (S.obj ⟶ X) :=
  (LinearAdjunction.homEquiv k (coinductionAdjunction G C) S X).finrank_eq

end Induction

variable (k : Type*) [Field k] [Linear k C] [∀ g : G, (act C g).Linear k]

/-- Finite length and Hom-finiteness are detected by the exact faithful functor `U`. -/
instance locallyFinite [FiniteAbelianCategory k C] : LocallyFinite k (EquivariantObject G C) :=
  locallyFiniteOfAction k G C

/-- Induction takes a projective separator `P` of `C` to one of `Cᴳ`. -/
instance finiteAbelian [Finite G] [FiniteAbelianCategory k C] :
    FiniteAbelianCategory k (EquivariantObject G C) := by
  obtain ⟨P,proj,sep⟩ := FiniteAbelianCategory.exists_projective_separator (C := C) k
  let := (inductionAdjunction G C).map_projective P proj
  exact FiniteAbelianCategory.ofProjectiveSeparator k ((induction G C).obj P)
    (sep.leftAdjoint_obj (inductionAdjunction G C))

/-- If the only endomorphisms of `U X` are scalars, then the only
equivariant endomorphisms of `X` are scalars. -/
theorem scalarEnd (X : EquivariantObject G C)
    (h : Function.Bijective (algebraMap k (End X.obj))) :
    Function.Bijective (algebraMap k (End X)) :=
  bijective_algebraMap_end_of_faithful (forget G C) X h

end CatLib.EquivariantObject
