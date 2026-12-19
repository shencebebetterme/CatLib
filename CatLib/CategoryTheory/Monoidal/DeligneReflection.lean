/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:58:11 +08:00
-/
module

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
    [MonoidalCategory (C × D)] [MonoidalCategory P] [RigidCategory P]
    [MonoidalPreadditive P] [MonoidalLinear k P]
    [MonoidalCategory A] [RigidCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    (T : DeligneTensorProduct.{v,u} k C D P) [T.tensor.obj.Monoidal]
    {F G : P ⥤ A} [F.Linear k] [PreservesFiniteColimits F] [G.Linear k] [PreservesFiniteColimits G]
    [F.Monoidal] [G.Monoidal]
local notation "J" => T.tensor.obj

/-- A monoidal comparison of right exact linear tensor functors on pure
pairs extends to the whole Deligne product. -/
theorem monoidallyIsomorphic_of_exterior
    (h : MonoidallyIsomorphic ((J) ⋙ F) ((J) ⋙ G)) : MonoidallyIsomorphic F G := by
  obtain ⟨i,hi⟩ := h
  have f : rightExactLinear k P A F := ⟨inferInstanceAs (PreservesFiniteColimits F),inferInstance⟩
  have g : rightExactLinear k P A G := ⟨inferInstanceAs (PreservesFiniteColimits G),inferInstance⟩
  let e : F ≅ G := {
    hom := T.extendHom f g i.hom
    inv := T.extendHom g f i.inv
    hom_inv_id := T.hom_ext f f (by intro x; simp)
    inv_hom_id := T.hom_ext g g (by intro x; simp) }
  have app (x : C × D) : e.hom.app ((J).obj x) = i.hom.app x := T.extendHom_app f g i.hom x
  let p : curriedTensorPre F ⟶ curriedTensorPre G := curriedTensorPreFunctor.map e.hom
  let q : curriedTensorPost F ⟶ curriedTensorPost G := curriedTensorPostFunctor.map e.hom
  have eq : (Functor.curriedTensorPreIsoPost F).hom ≫ q = p ≫
      (Functor.curriedTensorPreIsoPost G).hom := by
    apply T.hom₂_ext (tensorPre_bilinear F) (tensorPost_bilinear G)
    intro x y
    change μ F ((J).obj x) ((J).obj y) ≫ e.hom.app ((J).obj x ⊗ (J).obj y) =
      (e.hom.app ((J).obj x) ⊗ₘ e.hom.app ((J).obj y)) ≫ μ G _ _
    rw [← cancel_mono (G.map (μ (J) x y)),Category.assoc,← e.hom.naturality,app,app,app,
      Category.assoc,← Category.assoc]
    exact hi.tensor x y
  let : IsIso (e.hom.app (𝟙_ P)) := (e.app (𝟙_ P)).isIso_hom
  exact ⟨e,isMonoidal_of_tensor e.hom fun X Y => NatTrans.congr_app (NatTrans.congr_app eq X) Y⟩

end CatLib.DeligneTensorProduct
