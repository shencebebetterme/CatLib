/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:58:11 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneChange
public import CatLib.CategoryTheory.Monoidal.DeligneBraidedDescent
public import CatLib.CategoryTheory.Monoidal.PairSections

/-! # Monoidal isomorphisms are detected on exterior products -/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C D P : Type*} [Category* C] [Category* D] [Category* P]
    [Abelian C] [Abelian D] [Abelian P] [Linear k C] [Linear k D] [Linear k P]
    {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
    (T : DeligneTensorProduct.{v,u} k C D P)
    {F G : P ⥤ A} [F.Linear k] [PreservesFiniteColimits F] [G.Linear k] [PreservesFiniteColimits G]
local notation "J" => T.tensor.obj

/-- Any isomorphism of the restrictions of two right exact linear functors
extends uniquely to the whole Deligne product. -/
theorem existsUnique_iso_of_exterior (i : (J) ⋙ F ≅ (J) ⋙ G) :
    ∃! e : F ≅ G, isoWhiskerLeft (J) e = i := by
  have f : rightExactLinear k P A F := ⟨inferInstanceAs (PreservesFiniteColimits F), inferInstance⟩
  have g : rightExactLinear k P A G := ⟨inferInstanceAs (PreservesFiniteColimits G), inferInstance⟩
  refine ⟨T.extendIsoTo f g i, ?_, ?_⟩
  · apply Iso.ext
    exact NatTrans.ext (funext fun x => T.extendIsoTo_app f g i x)
  · intro e he
    apply Iso.ext
    apply T.hom_ext f g
    intro x
    rw [extendIsoTo_app, ← he]
    rfl

variable [MonoidalCategory (C × D)] [MonoidalCategory P] [MonoidalCategory A]
    [T.tensor.obj.Monoidal] [F.Monoidal] [G.Monoidal]

/-- The extension is monoidal if its restriction is monoidal and both
sides of the tensor compatibility diagram are separately right exact
and linear. This form needs no duals. -/
theorem existsUnique_monoidalIso_of_exterior
    (hF : IsRightExactBilinear (k := k) (curriedTensorPre F))
    (hG : IsRightExactBilinear (k := k) (curriedTensorPost G))
    (i : (J) ⋙ F ≅ (J) ⋙ G) (hi : NatTrans.IsMonoidal i.hom) :
    ∃! e : F ≅ G, NatTrans.IsMonoidal e.hom ∧ isoWhiskerLeft (J) e = i := by
  obtain ⟨e, he, hu⟩ := T.existsUnique_iso_of_exterior i
  refine ⟨e, ⟨?_, he⟩, fun a ha => hu a ha.2⟩
  have app (x : C × D) : e.hom.app ((J).obj x) = i.hom.app x := by rw [← he]; rfl
  let p : curriedTensorPre F ⟶ curriedTensorPre G := curriedTensorPreFunctor.map e.hom
  let q : curriedTensorPost F ⟶ curriedTensorPost G := curriedTensorPostFunctor.map e.hom
  have eq : (Functor.curriedTensorPreIsoPost F).hom ≫ q = p ≫
      (Functor.curriedTensorPreIsoPost G).hom := by
    apply T.hom₂_ext hF hG
    intro x y
    change μ F ((J).obj x) ((J).obj y) ≫ e.hom.app ((J).obj x ⊗ (J).obj y) =
      (e.hom.app ((J).obj x) ⊗ₘ e.hom.app ((J).obj y)) ≫ μ G _ _
    rw [← cancel_mono (G.map (μ (J) x y)),Category.assoc,← e.hom.naturality,app,app,app,
      Category.assoc,← Category.assoc]
    exact hi.tensor x y
  let : IsIso (e.hom.app (𝟙_ P)) := (e.app (𝟙_ P)).isIso_hom
  exact isMonoidal_of_tensor e.hom fun X Y => NatTrans.congr_app (NatTrans.congr_app eq X) Y

variable [RigidCategory P] [MonoidalPreadditive P] [MonoidalLinear k P]
    [RigidCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

/-- A monoidal comparison of right exact linear tensor functors on pure
pairs extends to the whole Deligne product. -/
theorem monoidallyIsomorphic_of_exterior
    (h : MonoidallyIsomorphic ((J) ⋙ F) ((J) ⋙ G)) : MonoidallyIsomorphic F G := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨e, ⟨he, _⟩, _⟩ := T.existsUnique_monoidalIso_of_exterior
    (tensorPre_bilinear F) (tensorPost_bilinear G) i hi
  exact ⟨e, he⟩

end CatLib.DeligneTensorProduct
