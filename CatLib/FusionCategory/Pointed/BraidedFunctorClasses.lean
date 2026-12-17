/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.FusionCategory.Pointed.BraidedReconstruction
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Pointed braided fusion categories with functors up to tensor isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
universe u

/-- A bundled pointed braided fusion category with k-small Hom spaces. -/
structure PointedBraidedFusion (k : Type u) [Field k] where
  carrier : Type (u+1)
  [category : Category.{u} carrier]
  [fusion : PointedFusionCategory k carrier]
  [braiding : BraidedCategory carrier]

attribute [instance] PointedBraidedFusion.category PointedBraidedFusion.fusion PointedBraidedFusion.braiding

namespace PointedBraidedFusion
variable {k : Type u} [Field k]

/-- An actual k-linear braided tensor functor between the two categories. -/
structure Arrow (C D : PointedBraidedFusion k) where
  F : C.carrier ⥤ D.carrier
  [additive : F.Additive]
  [linear : F.Linear k]
  [braided : F.Braided]

attribute [instance] Arrow.additive Arrow.linear Arrow.braided

/-- These arrows satisfy EGNO’s faithfulness and exactness requirements for tensor functors. -/
theorem Arrow.isTensorFunctor {C D : PointedBraidedFusion k} (F : Arrow C D) : IsTensorFunctor k F.F := by
  let : Simple (𝟙_ C.carrier) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D.carrier) := FusionCategory.simpleUnit k
  let (X : C.carrier) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) X
  let : Limits.PreservesFiniteColimits F.F := (exact_of_all_projective F.F).2
  exact isTensorFunctor_of_rightExactMonoidal k F.F (Simple.not_isZero _)

instance (C D : PointedBraidedFusion k) : Setoid (Arrow C D) where
  r F G := MonoidallyIsomorphic F.F G.F
  iseqv := ⟨fun F => MonoidallyIsomorphic.refl F.F, MonoidallyIsomorphic.symm, MonoidallyIsomorphic.trans⟩

def Arrow.id (C : PointedBraidedFusion k) : Arrow C C := ⟨𝟭 C.carrier⟩
def Arrow.comp {C D E : PointedBraidedFusion k} (F : Arrow C D) (G : Arrow D E) : Arrow C E := ⟨F.F ⋙ G.F⟩

/-- The morphisms are the quotient by the actual relation of monoidal natural
isomorphism. -/
instance : Category (PointedBraidedFusion k) where
  Hom C D := Quotient (inferInstance : Setoid (Arrow C D))
  id C := Quotient.mk' (Arrow.id C)
  comp := Quotient.map₂ Arrow.comp (fun _ _ h _ _ h' => (h.whiskerRight _).trans (h'.whiskerLeft _))
  id_comp := by
    intro C D f
    induction f using Quotient.inductionOn with
    | _ F => exact Quotient.sound ⟨F.F.leftUnitor, inferInstanceAs (NatTrans.IsMonoidal F.F.leftUnitor.hom)⟩
  comp_id := by
    intro C D f
    induction f using Quotient.inductionOn with
    | _ F => exact Quotient.sound (MonoidallyIsomorphic.rightUnitor F.F)
  assoc := by
    intro C D E T f g h
    induction f,g,h using Quotient.inductionOn₃ with
    | _ F G H => exact Quotient.sound (MonoidallyIsomorphic.assoc F.F G.F H.F)

/-- A linear braided equivalence gives an isomorphism in the quotient category. -/
def isoOfEquivalence {C D : PointedBraidedFusion k} (e : LinearBraidedEquivalence k C.carrier D.carrier) :
    C ≅ D where
  hom := Quotient.mk' (show Arrow C D from ⟨e.equiv.functor⟩)
  inv := Quotient.mk' (show Arrow D C from ⟨e.symm.equiv.functor⟩)
  hom_inv_id := by
    let := e.equiv.inverseMonoidal
    exact Quotient.sound (MonoidallyIsomorphic.unit e.equiv).symm
  inv_hom_id := Quotient.sound (MonoidallyIsomorphic.counit e.equiv)

end PointedBraidedFusion
end CatLib
