/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:01:11 +08:00
-/
module
public import CatLib.TensorCategory.BraidedEquivalence.Over

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.CategoryTheory.Linear.BraidedComparison

/-! # Equivalence of marked braided extensions -/
@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEmbedding
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
section
variable {k : Type*} [Field k] {B C D E : Type*}
    [Category* B] [Category* C] [Category* D] [Category* E]
    [MonoidalCategory B] [BraidedCategory B] [Preadditive B] [Linear k B]
    [MonoidalCategory C] [BraidedCategory C] [Preadditive C] [Linear k C]
    [MonoidalCategory D] [BraidedCategory D] [Preadditive D] [Linear k D]
    [MonoidalCategory E] [BraidedCategory E] [Preadditive E] [Linear k E]

/-- The equivalence over the base of two linear braided embeddings. -/
abbrev Over (i : LinearBraidedEmbedding k B C) (j : LinearBraidedEmbedding k B D) : Prop :=
  LinearBraidedEquivalence.Over k i.F j.F

namespace Over
variable {i : LinearBraidedEmbedding k B C} {j : LinearBraidedEmbedding k B D}
    {l : LinearBraidedEmbedding k B E}

theorem refl (i : LinearBraidedEmbedding k B C) : Over i i :=
  LinearBraidedEquivalence.Over.refl i.F

theorem symm (h : Over i j) : Over j i := LinearBraidedEquivalence.Over.symm h

theorem trans (h : Over i j) (m : Over j l) : Over i l :=
  LinearBraidedEquivalence.Over.trans h m

end Over
end

namespace Over
universe u
variable {k : Type u} [Field k] {B C D E : Type (u+1)}
  [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [BraidedFusionCategory k B] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  [BraidedFusionCategory k E]
variable {i : LinearBraidedEmbedding k B C} {j : LinearBraidedEmbedding k B D}

attribute [local instance] Abelian.hasFiniteBiproducts

/-- It suffices to give a common category of homogeneous generators and
match both markings on these generators. -/
theorem generators {H : Type (u+1)} [Category.{u} H] [Preadditive H] [Linear k H]
    [MonoidalCategory H] [MonoidalPreadditive H] [BraidedCategory H]
    (J : TensorGenerators k H C) (K : TensorGenerators k H D)
    (hj : J.RespectsBraiding) (hk : K.RespectsBraiding)
    (L : B ⥤ H) [L.Monoidal]
    (v : L ⋙ J.functor ≅ i.F) [v.hom.IsMonoidal]
    (w : L ⋙ K.functor ≅ j.F) [w.hom.IsMonoidal] : Over i j := by
  let e := J.compare K
  let E : LinearBraidedEquivalence k C D := {
    equiv := e.equiv
    braided := e.braided hj hk
    additive := e.additive
    linear := e.linear }
  exact ⟨E,Functor.isoWhiskerRight v.symm e.equiv.functor ≪≫
    Functor.associator L J.functor _ ≪≫ Functor.isoWhiskerLeft L e.iso ≪≫ w,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight v.inv e.equiv.functor ≫
      (Functor.associator L J.functor _).hom ≫ Functor.whiskerLeft L e.iso.hom ≫ w.hom))⟩

end Over
end CatLib.LinearBraidedEmbedding
