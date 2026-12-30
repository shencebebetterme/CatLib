/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:25:00 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Deligne
public import CatLib.TensorCategory.Ribbon.LinearEquivalence
public import CatLib.TensorCategory.Deligne.BraidedPairs
public import CatLib.TensorCategory.Deligne.Factors
public import CatLib.TensorCategory.Deligne.Map

/-! # Ribbon products and additive functors

Testing the twist on exterior pairs suffices for any additive functor
from a Deligne product. In particular, twist-preserving tensor functors
induce a twist-preserving functor on the matrix models.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory TensorCategory FusionCenter
universe v w
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace TensorCategory.IsDeligneProduct
variable {k : Type*} [Field k]
    {A B P : Type*} [Category.{v} A] [Category.{v} B] [Category.{v} P]
    [Preadditive A] [Preadditive B] [Preadditive P] [Linear k A] [Linear k B] [Linear k P]
    {T : A × B ⥤ P} (hT : IsDeligneProduct k T)
    {V : Type*} [Category* V] [Preadditive V]
    (H : P ⥤ V) [H.Additive]

include hT in
/-- For an additive functor, preservation of a specified twist can
be checked on any naturally isomorphic presentation of the pure pairs. -/
theorem preservesTwist_iff {a : 𝟭 A ≅ 𝟭 A} {b : 𝟭 B ≅ 𝟭 B} {p : 𝟭 P ≅ 𝟭 P}
    (hp : IsProdTwist T a b p) (t : 𝟭 V ≅ 𝟭 V)
    {J : A × B ⥤ V} (i : T ⋙ H ≅ J) :
    PreservesTwist H p t ↔ ∀ U W, J.map (Prod.mkHom (a.hom.app U) (b.hom.app W)) =
      t.hom.app (J.obj (U,W)) := by
  have eq (U : A) (W : B) :
      H.map (p.hom.app (T.obj (U,W))) = t.hom.app (H.obj (T.obj (U,W))) ↔
        J.map (Prod.mkHom (a.hom.app U) (b.hom.app W)) = t.hom.app (J.obj (U,W)) := by
    rw [hp U W]
    rw [← cancel_mono (i.hom.app (U,W)), ← cancel_epi (i.hom.app (U,W))]
    exact (congrArg₂ Eq (i.hom.naturality (Prod.mkHom (a.hom.app U) (b.hom.app W)))
      (t.hom.naturality (i.hom.app (U,W))).symm).to_iff
  refine ⟨fun h U W => (eq U W).mp (h _), fun h X => ?_⟩
  have e : Functor.whiskerRight p.hom H = Functor.whiskerLeft H t.hom :=
    hT.app_ext _ _ fun z => (eq z.1 z.2).mpr (h _ _)
  exact NatTrans.congr_app e X

end TensorCategory.IsDeligneProduct

namespace DeligneTensorProduct
attribute [local instance] productBraiding
variable (k : Type*) [Field k]
    {A B : Type*} [Category.{v} A] [Category.{v} B]
    [Preadditive A] [Preadditive B] [Linear k A] [Linear k B]
    [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalPreadditive A] [MonoidalPreadditive B] [MonoidalLinear k A] [MonoidalLinear k B]
    [RigidCategory A] [RigidCategory B] [BraidedCategory A] [BraidedCategory B]
    (r : RibbonStructure A) (s : RibbonStructure B)

/-- The product of ribbon structures on two rigid braided linear categories. -/
def productRibbon : RibbonStructure (FusionProduct k A B) :=
  (isDeligneProduct_purePairs k A B).ribbon (isProdBraided_purePairs k A B) r s

theorem productRibbon_pair (X : A) (Y : B) :
    (productRibbon k r s).θ.hom.app ((purePairs k A B).obj (X,Y)) =
      (purePairs k A B).map (Prod.mkHom (r.θ.hom.app X) (s.θ.hom.app Y)) :=
  (isDeligneProduct_purePairs k A B).ribbon_twist (isProdBraided_purePairs k A B) r s X Y

theorem productRibbon_left (X : A) :
    (leftFactor k A B).map (r.θ.hom.app X) =
      (productRibbon k r s).θ.hom.app ((leftFactor k A B).obj X) := by
  have q := productRibbon_pair k r s X (𝟙_ B)
  rw [twist_tensorUnit s.toBraidingTwist] at q
  exact q.symm

theorem productRibbon_right (Y : B) :
    (rightFactor k A B).map (s.θ.hom.app Y) =
      (productRibbon k r s).θ.hom.app ((rightFactor k A B).obj Y) := by
  have q := productRibbon_pair k r s (𝟙_ A) Y
  rw [twist_tensorUnit r.toBraidingTwist] at q
  exact q.symm

variable {r s}
    {C D : Type*} [Category.{w} C] [Category.{w} D]
    [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]
    [MonoidalCategory C] [MonoidalCategory D]
    [MonoidalPreadditive C] [MonoidalPreadditive D] [MonoidalLinear k C] [MonoidalLinear k D]
    [RigidCategory C] [RigidCategory D] [BraidedCategory C] [BraidedCategory D]
    {t : RibbonStructure C} {u : RibbonStructure D}

/-- No fullness or essential surjectivity of either tensor functor is required. -/
theorem matrixMap_preservesTwist (F : A ⥤ C) (G : B ⥤ D)
    [F.Additive] [G.Additive] [F.Linear k] [G.Linear k] [F.Monoidal] [G.Monoidal]
    (h : PreservesTwist F r.θ t.θ) (g : PreservesTwist G s.θ u.θ) :
    PreservesTwist (matrixMap k F G) (productRibbon k r s).θ (productRibbon k t u).θ := by
  apply ((isDeligneProduct_purePairs k A B).preservesTwist_iff _
    (productRibbon_pair k r s) _ (matrixMapIso k F G)).mpr
  intro X Y
  change (purePairs k C D).map
    (Prod.mkHom (F.map (r.θ.hom.app X)) (G.map (s.θ.hom.app Y))) = _
  rw [h X,g Y]
  exact (productRibbon_pair k t u _ _).symm

variable {k}

/-- Linear ribbon equivalences on the factors induce a linear ribbon
equivalence on the product. The two products can have different Hom universes. -/
theorem ribbonCongr (h : RibbonStructure.EquivalentOver k r t)
    (g : RibbonStructure.EquivalentOver k s u) :
    RibbonStructure.EquivalentOver k (productRibbon k r s) (productRibbon k t u) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := g
  exact ⟨braidedProduct e f, matrixMap_preservesTwist k e.equiv.functor f.equiv.functor
    (r := r) (s := s) (t := t) (u := u) he hf⟩

end DeligneTensorProduct
end CatLib
