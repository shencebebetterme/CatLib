/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:00:54 +08:00
-/
module

public import CatLib.FusionCategory.MugerBraidedDecomposition
public import CatLib.CategoryTheory.Abelian.DeligneMultilinear
public import CatLib.TensorCategory.Ribbon.Pullback
public import CatLib.FusionCategory.Finiteness.ModularEquivalence

/-! # Ribbon compatibility of Müger splitting

For an arbitrary Deligne product the two twists define a natural
endomorphism of the identity by extension from exterior products. For
Müger's factors the double braiding is trivial, so multiplication intertwines
this endomorphism with the ambient twist. Faithfulness then detects the
ribbon axioms. See Müger, *On the structure of modular categories*, Theorem 4.2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits DeligneTensorProduct
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
universe u v

namespace DeligneTensorProduct
variable {k : Type*} [Field k] {A B : Type*} [Category* A] [Category* B]
  {P : Type u} [Category.{v} P] [Abelian A] [Abelian B] [Abelian P]
  [Linear k A] [Linear k B] [Linear k P]
  (T : DeligneTensorProduct.{v,u} k A B P)
  (a : 𝟭 A ⟶ 𝟭 A) (b : 𝟭 B ⟶ 𝟭 B)

theorem rexId : rightExactLinear k P P (𝟭 P) :=
  ⟨inferInstanceAs (PreservesFiniteColimits (𝟭 P)), inferInstance⟩

/-- The product of natural endomorphisms of the two identity functors.
Only the abelian Deligne universal property is used. -/
def productEnd : 𝟭 P ⟶ 𝟭 P :=
  T.extendHom rexId rexId
    { app := fun X => T.tensor.obj.map (a.app X.1 ×ₘ b.app X.2)
      naturality := by
        intro X Y f
        change T.tensor.obj.map f ≫ _ = _ ≫ T.tensor.obj.map f
        rw [← Functor.map_comp, ← Functor.map_comp]
        apply congrArg T.tensor.obj.map
        exact Prod.ext (a.naturality f.1) (b.naturality f.2) }

/-- On every exterior pair the product acts componentwise. -/
@[simp] theorem productEnd_app (X : A) (Y : B) :
    (T.productEnd a b).app (T.tensor.obj.obj (X,Y)) =
      T.tensor.obj.map (a.app X ×ₘ b.app Y) := by
  unfold productEnd
  rw [extendHom_app]

/-- A natural endomorphism is the product exactly when it has the prescribed
components on exterior pairs. -/
theorem eq_productEnd_iff (t : 𝟭 P ⟶ 𝟭 P) :
    t = T.productEnd a b ↔ ∀ X Y,
      t.app (T.tensor.obj.obj (X,Y)) = T.tensor.obj.map (a.app X ×ₘ b.app Y) := by
  refine ⟨fun e X Y => e ▸ T.productEnd_app a b X Y, fun h => ?_⟩
  apply T.hom_ext rexId rexId
  rintro ⟨X,Y⟩
  exact (h X Y).trans (T.productEnd_app a b X Y).symm

/-- A comparison on exterior pairs determines the action on the product
of natural endomorphisms throughout the Deligne category. -/
theorem map_productEnd {D : Type u} [Category.{v} D] [Abelian D] [Linear k D]
    (F : P ⥤ D) (rex : rightExactLinear k _ _ F) (t : 𝟭 D ⟶ 𝟭 D)
    {H : A × B ⥤ D} (i : T.tensor.obj ⋙ F ≅ H)
    (h : ∀ U V, H.map (a.app U ×ₘ b.app V) = t.app (H.obj (U,V))) (X : P) :
    F.map ((T.productEnd a b).app X) = t.app (F.obj X) := by
  have eq : Functor.whiskerRight (T.productEnd a b) F = Functor.whiskerLeft F t := by
    apply T.hom_ext rex rex
    rintro ⟨U,V⟩
    change F.map ((T.productEnd a b).app (T.tensor.obj.obj (U,V))) = _
    rw [productEnd_app]
    apply (cancel_mono (i.hom.app (U,V))).mp
    exact (i.hom.naturality (a.app U ×ₘ b.app V)).trans
      ((congrArg (i.hom.app (U,V) ≫ ·) (h U V)).trans (t.naturality (i.hom.app (U,V))))
  exact NatTrans.congr_app eq X

end DeligneTensorProduct

namespace ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory fusionProductCategory productBraiding
section
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [BraidedFusionCategory k C]
    (S : ClosedSimpleClasses k C) (r : RibbonStructure C)

/-- Balancing restricted to a centralizing pair of factors. -/
theorem pair_twist (T : ClosedSimpleClasses k C) (X : S.Category) (Y : T.Category)
    (h : Centralizes X.obj Y.obj) :
    S.property.ι.map ((r.pullback S.property.ι).θ.hom.app X) ⊗ₘ
      T.property.ι.map ((r.pullback T.property.ι).θ.hom.app Y) =
      r.θ.hom.app (X.obj ⊗ Y.obj) := by
  rw [RibbonStructure.map_pullback,RibbonStructure.map_pullback,r.tensor,
    show (doubleBraiding X.obj Y.obj).hom = 𝟙 _ from h,Category.id_comp]
  rfl

/-- On a pair of objects in the complementary subcategories, balancing
reduces the ambient twist to the tensor product of the restricted twists. -/
theorem multiplication_twist (X : S.Category) (Y : S.centralizer.Category) :
    S.multiplication.map ((r.pullback S.property.ι).θ.hom.app X ×ₘ
      (r.pullback S.centralizer.property.ι).θ.hom.app Y) =
      r.θ.hom.app (X.obj ⊗ Y.obj) := by
  have h := (congrFun (centralizerClasses_property k S.property) Y.obj).mp
    Y.property X.obj X.property
  exact S.pair_twist r S.centralizer X Y h.symm
end

variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type (u+1)} [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C)
  (nd : IsMugerNondegenerate S.Category) (r : RibbonStructure C)

local notation "T" => ofFusion k S.Category S.centralizer.Category
local notation "F" => Equivalence.functor (LinearBraidedEquivalence.equiv (S.mugerBraidedEquivalence nd))
local notation "a" => Iso.hom (BraidingTwist.θ (RibbonStructure.toBraidingTwist (r.pullback S.property.ι)))
local notation "b" => Iso.hom (BraidingTwist.θ (RibbonStructure.toBraidingTwist (r.pullback S.centralizer.property.ι)))

/-- Multiplication preserves the independently defined product of the two
twists on every object of the Deligne product. -/
theorem muger_map_productEnd (X : FusionProduct k S.Category S.centralizer.Category) :
    (F).map (((T).productEnd (a) (b)).app X) = r.θ.hom.app ((F).obj X) := by
  have rex : rightExactLinear k _ C (F) := ((T).lift S.multiplicationBilinear).property
  exact (T).map_productEnd (a) (b) (F) rex r.θ.hom
    (S.mugerBraidedEquivalenceExterior nd) (S.multiplication_twist r) X

include nd

/-- The product endomorphism is the twist of a ribbon structure, as can be
tested after applying the fully faithful braided multiplication functor. -/
theorem muger_exists_productRibbon :
    ∃ t : RibbonStructure (FusionProduct k S.Category S.centralizer.Category),
      t.θ.hom = (T).productEnd (a) (b) := by
  refine ⟨r.pullback (F), ?_⟩
  apply NatTrans.ext
  funext X
  apply (F).map_injective
  rw [RibbonStructure.map_pullback, S.muger_map_productEnd nd r X]

/-- The splitting preserves any product ribbon whose components on exterior
objects are the two restricted twists. -/
theorem mugerRibbonEquivalence
    (t : RibbonStructure (FusionProduct k S.Category S.centralizer.Category))
    (ht : ∀ X Y, t.θ.hom.app ((T).tensor.obj.obj (X,Y)) =
      (T).tensor.obj.map ((a).app X ×ₘ (b).app Y)) :
    RibbonStructure.EquivalentOver k t r := by
  refine ⟨S.mugerBraidedEquivalence nd, fun X => ?_⟩
  rw [((T).eq_productEnd_iff (a) (b) t.θ.hom).mpr ht]
  exact S.muger_map_productEnd nd r X

/-- Müger, Theorem 4.2. The product of the restricted ribbons exists and
the ambient category is ribbon equivalent to that product. The ambient
category may even be degenerate, as only the first factor is required
to have trivial Müger center. -/
theorem mugerRibbonSplitting :
    ∃ t : RibbonStructure (FusionProduct k S.Category S.centralizer.Category),
      (∀ X Y, t.θ.hom.app ((T).tensor.obj.obj (X,Y)) =
        (T).tensor.obj.map ((a).app X ×ₘ (b).app Y)) ∧
      RibbonStructure.EquivalentOver k r t := by
  obtain ⟨t,h⟩ := S.muger_exists_productRibbon nd r
  have ht := ((T).eq_productEnd_iff (a) (b) t.θ.hom).mp h
  exact ⟨t,ht,(S.mugerRibbonEquivalence nd r t ht).symm⟩

end ClosedSimpleClasses
end CatLib
