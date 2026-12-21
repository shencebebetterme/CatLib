/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 06:01:11 +08:00
-/
module

public import CatLib.FusionCategory.BraidedEmbedding
public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.CategoryTheory.Linear.BraidedComparison

/-! # Equivalence of marked braided extensions -/
@[expose] public section
noncomputable section
namespace CatLib.LinearBraidedEmbedding
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] {B C D E : Type (u+1)}
  [Category.{u} B] [Category.{u} C] [Category.{u} D] [Category.{u} E]
  [BraidedFusionCategory k B] [BraidedFusionCategory k C] [BraidedFusionCategory k D]
  [BraidedFusionCategory k E]
variable {i : LinearBraidedEmbedding k B C} {j : LinearBraidedEmbedding k B D}
    {l : LinearBraidedEmbedding k B E}

/-- An equivalence of the ambient braided categories, with a monoidal
comparison between the two inclusions of the fixed base. -/
def Over (i : LinearBraidedEmbedding k B C) (j : LinearBraidedEmbedding k B D) : Prop :=
  ∃ e : LinearBraidedEquivalence k C D, ∃ a : i.F ⋙ e.equiv.functor ≅ j.F, a.hom.IsMonoidal

namespace Over

theorem refl (i : LinearBraidedEmbedding k B C) : Over i i :=
  ⟨LinearBraidedEquivalence.refl, i.F.rightUnitor, inferInstanceAs i.F.rightUnitor.hom.IsMonoidal⟩

theorem symm (h : Over i j) : Over j i := by
  obtain ⟨e,a,ha⟩ := h
  let := e.equiv.inverseMonoidal
  let q := Functor.isoWhiskerRight a.symm e.equiv.inverse ≪≫
    Functor.associator i.F e.equiv.functor e.equiv.inverse ≪≫
    Functor.isoWhiskerLeft i.F e.equiv.unitIso.symm ≪≫ i.F.rightUnitor
  refine ⟨e.symm,q,?_⟩
  exact (inferInstance : NatTrans.IsMonoidal (Functor.whiskerRight a.inv e.equiv.inverse ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft i.F e.equiv.unitIso.inv ≫
    i.F.rightUnitor.hom))

theorem trans (h : Over i j) (m : Over j l) : Over i l := by
  obtain ⟨e,a,ha⟩ := h
  obtain ⟨f,b,hb⟩ := m
  exact ⟨e.trans f,(Functor.associator i.F _ _).symm ≪≫
    Functor.isoWhiskerRight a f.equiv.functor ≪≫ b,
    inferInstanceAs (NatTrans.IsMonoidal ((Functor.associator i.F _ _).inv ≫
      Functor.whiskerRight a.hom f.equiv.functor ≫ b.hom))⟩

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