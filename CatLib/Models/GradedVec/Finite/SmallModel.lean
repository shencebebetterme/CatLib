/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.VecG
public import Mathlib.Algebra.Module.ULift
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Adjunction.Limits

@[expose] public section
open CatLib
/-! # A small model of finite-dimensional graded spaces -/

open CategoryTheory Limits

namespace CatLib.FusionCategory.GradedVect

universe u v w

set_option linter.checkUnivs false in -- the universe of the objects is free
/-- An object of the small model: a dimension in each degree. -/
structure SmallModel (k : Type w) (L : Type) : Type u where
  /-- The dimension in each degree. -/
  mult : L → ℕ

namespace SmallModel

variable {k : Type w} [Field k] {L : Type} [Fintype L]

/-- The graded space with the given dimensions. -/
abbrev space (n : SmallModel.{u} k L) : GradedVect k L :=
  ⟨Σ x, Fin (n.mult x), Sigma.fst⟩

noncomputable instance category : Category.{max v w} (SmallModel.{u} k L) where
  Hom X Y := ULift.{v} (X.space ⟶ Y.space)
  id X := ⟨𝟙 X.space⟩
  comp f g := ⟨f.down ≫ g.down⟩

noncomputable instance preadditive : Preadditive.{max v w} (SmallModel.{u} k L) where
  homGroup X Y := inferInstanceAs (AddCommGroup (ULift.{v} (X.space ⟶ Y.space)))
  add_comp _ _ _ f f' g := ULift.ext (Preadditive.add_comp _ _ _ f.down f'.down g.down)
  comp_add _ _ _ f g g' := ULift.ext (Preadditive.comp_add _ _ _ f.down g.down g'.down)

noncomputable instance linear : Linear k (SmallModel.{u} k L) where
  homModule X Y := inferInstanceAs (Module k (ULift.{v} (X.space ⟶ Y.space)))
  smul_comp _ _ _ r f g := ULift.ext (Linear.smul_comp _ _ _ r f.down g.down)
  comp_smul _ _ _ f r g := ULift.ext (Linear.comp_smul _ _ _ f.down r g.down)

variable (k L) in
/-- The graded spaces of the dimension vectors. -/
@[simps]
noncomputable def toGradedVect : SmallModel.{u} k L ⥤ GradedVect k L where
  obj := space
  map f := f.down

instance : (toGradedVect.{u, w, v} k L).Additive where

instance : (toGradedVect.{u, w, v} k L).Linear k where

instance : (toGradedVect.{u, w, v} k L).Faithful where
  map_injective h := ULift.ext h

instance : (toGradedVect.{u, w, v} k L).Full where
  map_surjective f := ⟨⟨f⟩, rfl⟩

/-- The dimension vector of a graded space. -/
noncomputable def ofSpace (X : GradedVect k L) : SmallModel.{u} k L :=
  open scoped Classical in
  ⟨fun x => Fintype.card {s : X.Index // X.degree s = x}⟩

open scoped Classical in
/-- The reindexing of the graded space of the dimension vector of `X` by the basis of `X`. -/
noncomputable def ofSpaceIndex (X : GradedVect k L) : (ofSpace.{u} X).space.Index ≃ X.Index :=
  (Equiv.sigmaCongrRight fun x => (Fintype.equivFin {s : X.Index // X.degree s = x}).symm).trans
    (Equiv.sigmaFiberEquiv X.degree)

open scoped Classical in
/-- A graded space is isomorphic to the one of its dimension vector by a permutation of bases. -/
noncomputable def spaceIso (X : GradedVect k L) : (ofSpace.{u} X).space ≅ X :=
  VecG.monomialIso (ofSpaceIndex.{u} X) (fun a => ((Fintype.equivFin _).symm a.2).2) fun _ => 1

instance : (toGradedVect.{u, w, v} k L).EssSurj where
  mem_essImage X := ⟨ofSpace X, ⟨spaceIso.{u} X⟩⟩

instance : (toGradedVect.{u, w, v} k L).IsEquivalence where

noncomputable instance abelian : Abelian.{max v w} (SmallModel.{u} k L) :=
  have : HasFiniteProducts (SmallModel.{u} k L) :=
    ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (toGradedVect.{u, w, v} k L)⟩
  abelianOfEquivalence (toGradedVect.{u, w, v} k L)

end SmallModel

end CatLib.FusionCategory.GradedVect
