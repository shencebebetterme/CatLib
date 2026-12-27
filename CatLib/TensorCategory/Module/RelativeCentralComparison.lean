/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:21:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeMonoidal

/-! # Central comparisons for monoidal relative products

A comparison on the underlying tensor categories respects a prescribed
outer action in the center as soon as both products implement its
half-braiding by the same crossing on exterior objects.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace FusionCenter
variable {X P Q : Type*} [Category* X] [Category* P] [Category* Q]
    [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory Q]
    (U : X ⥤ P) [U.Monoidal] (K : P ⥤ Q) [K.Monoidal] [K.IsEquivalence]
    (V : X ⥤ Q) [V.Monoidal] (i : U ⋙ K ≅ V) [i.hom.IsMonoidal]
    {x y : X} (s : x ⊗ y ⟶ y ⊗ x)

/-- Compatibility of a chosen comparison with a crossing on an exterior object. -/
def Crosses (Z : Center P) (a : U.obj x ⟶ Z.1) : Prop :=
  a ▷ U.obj y ≫ (Z.2.β (U.obj y)).hom =
    μ U x y ≫ U.map s ≫ δ U y x ≫ U.obj y ◁ a

omit [K.IsEquivalence] in
private theorem carry (W : Center Q) (b : V.obj x ⟶ W.1)
    (h : Crosses V s W b) : Crosses (U ⋙ K) s W (i.hom.app x ≫ b) := by
  let J := U ⋙ K
  have e₁ : (i.hom.app x ⊗ₘ i.hom.app y) ≫ μ V x y = μ J x y ≫ i.hom.app (x ⊗ y) :=
    by rw [← NatTrans.IsMonoidal.tensor]
  have e₂ : i.hom.app (y ⊗ x) ≫ δ V y x = δ J y x ≫ (i.hom.app y ⊗ₘ i.hom.app x) := by
    apply (cancel_epi (μ J y x)).mp
    erw [← assoc, NatTrans.IsMonoidal.tensor, assoc, Functor.Monoidal.μ_δ,
      comp_id, Functor.Monoidal.μ_δ_assoc]
  have w := congrArg ((i.hom.app x ⊗ₘ i.hom.app y) ≫ ·) h
  erw [reassoc_of% e₁, reassoc_of% (i.hom.naturality s).symm, reassoc_of% e₂] at w
  unfold Crosses
  apply (cancel_mono (i.hom.app y ▷ W.1)).mp
  simp only [assoc, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  rw [← W.2.naturality, ← whisker_exchange_assoc, whisker_exchange]
  simp only [tensorHom_def (i.hom.app x), tensorHom_def' (i.hom.app y),assoc] at w
  exact w

theorem map_crosses (Z : Center P) (a : U.obj x ⟶ Z.1) (h : Crosses U s Z a) :
    Crosses (U ⋙ K) s ((mapEquivalence K).obj Z) (K.map a) := by
  unfold Crosses at *
  erw [mapEquivalence_crossing K Z (U.obj y)]
  simp only [Functor.comp_obj, Functor.comp_map, comp_μ, comp_δ, assoc]
  rw [μ_natural_left_assoc, ← K.map_comp_assoc, h]
  simp only [K.map_comp, assoc, δ_natural_right]

theorem compare_crosses (Z : Center P) (W : Center Q)
    (a : U.obj x ⟶ Z.1) (b : V.obj x ≅ W.1) (t : W.1 ⟶ K.obj Z.1)
    (ht : (i.hom.app x ≫ b.hom) ≫ t = K.map a)
    (ha : Crosses U s Z a) (hb : Crosses V s W b.hom) :
    t ▷ K.obj (U.obj y) ≫ (((mapEquivalence K).obj Z).2.β (K.obj (U.obj y))).hom =
      (W.2.β (K.obj (U.obj y))).hom ≫ K.obj (U.obj y) ◁ t := by
  have v := carry U K V i s W b.hom hb
  have w := map_crosses U K s Z a ha
  unfold Crosses at v w
  apply (cancel_epi ((i.hom.app x ≫ b.hom) ▷ K.obj (U.obj y))).mp
  erw [← comp_whiskerRight_assoc, ht, w, ← assoc _ (W.2.β _).hom, v]
  simp only [assoc, Functor.comp_obj]
  rw [← MonoidalCategory.whiskerLeft_comp, ht]

end FusionCenter

namespace RelativeDeligneTensorProduct
open Limits Functor
universe u v
variable {k : Type*} [Field k] {D M N P : Type*} {Q : Type u}
    [Category* D] [Category* M] [Category* N] [Category* P] [Category.{v} Q]
    [Abelian M] [Abelian N] [Abelian P] [Abelian Q]
    [Linear k M] [Linear k N] [Linear k P] [Linear k Q]
    [MonoidalCategory D] [MonoidalCategory P] [MonoidalCategory Q]
    [MonoidalPreadditive Q] [MonoidalLinear k Q]
    [∀ X : Q, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : Q, PreservesFiniteColimits (tensorRight X)]
    [MonoidalRightAction D M] [MonoidalLeftAction D N]
    (T : RelativeDeligneTensorProduct.{v,u} (C := D) (M := M) (N := N) (P := P) k)
    (K : P ⥤ Q) [K.Linear k] [PreservesFiniteColimits K]

omit [MonoidalCategory P] in
/-- To check commutation with a half-braiding through a right exact functor,
test only objects represented by an exterior product. -/
theorem comm_of_pairs (W Z : Center Q) (t : W.1 ⟶ Z.1)
    (h : ∀ x : M × N,
      let a := K.obj (T.tensor.obj.toFunctor.obj x)
      t ▷ a ≫ (Z.2.β a).hom = (W.2.β a).hom ≫ a ◁ t)
    (A : P) : t ▷ K.obj A ≫ (Z.2.β (K.obj A)).hom = (W.2.β (K.obj A)).hom ≫ K.obj A ◁ t := by
  let f : K ⋙ tensorLeft W.1 ⟶ K ⋙ tensorRight Z.1 := {
    app X := t ▷ K.obj X ≫ (Z.2.β (K.obj X)).hom
    naturality X Y g := by
      dsimp
      rw [whisker_exchange_assoc, Z.2.naturality, assoc] }
  let g : K ⋙ tensorLeft W.1 ⟶ K ⋙ tensorRight Z.1 := {
    app X := (W.2.β (K.obj X)).hom ≫ K.obj X ◁ t
    naturality X Y g := by
      dsimp
      rw [← assoc, W.2.naturality, assoc, assoc, whisker_exchange] }
  have p : f = g := T.ext_on_pairs
    ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩
    ⟨inferInstanceAs (PreservesFiniteColimits _),inferInstance⟩ h
  exact NatTrans.congr_app p A

variable [MonoidalCategory M] [MonoidalCategory N]
    {J : Type*} [Category* J] [MonoidalCategory J]
    [K.Monoidal] [K.IsEquivalence] [T.tensor.obj.toFunctor.Monoidal]
local notation "U" => T.tensor.obj.toFunctor

/-- A monoidal comparison carries the outer action in the center when
both actions realize the same crossings on exterior pairs. -/
theorem compare_over_of_monoidal (V : M × N ⥤ Q) [V.Monoidal]
    (i : (U) ⋙ K ≅ V) [i.hom.IsMonoidal]
    (W : J ⥤ M × N) [W.Monoidal] (σ : ∀ t x, W.obj t ⊗ x ⟶ x ⊗ W.obj t)
    (A : J ⥤ Center P) (B : J ⥤ Center Q) [A.Monoidal] [B.Monoidal]
    (a : W ⋙ (U) ≅ A ⋙ Center.forget P) (b : W ⋙ V ≅ B ⋙ Center.forget Q)
    [a.hom.IsMonoidal] [b.hom.IsMonoidal]
    (ha : ∀ t x, FusionCenter.Crosses (U) (σ t x) (A.obj t) (a.hom.app t))
    (hb : ∀ t x, FusionCenter.Crosses V (σ t x) (B.obj t) (b.hom.app t)) :
    MonoidallyIsomorphic B (A ⋙ FusionCenter.mapEquivalence K) := by
  let e := b.symm ≪≫ isoWhiskerLeft W i.symm ≪≫ (Functor.associator W (U) K).symm ≪≫
    isoWhiskerRight a K
  have he : e.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal
    (b.inv ≫ whiskerLeft W i.inv ≫ (Functor.associator W (U) K).inv ≫ whiskerRight a.hom K))
  refine FusionCenter.compareOver K A B e ?_ ?_
  · intro X Y
    have w := he.tensor X Y
    simp only [comp_μ,Center.forget_μ,id_comp,Functor.comp_obj] at w
    exact w
  · intro t S
    have q : (i.hom.app (W.obj t) ≫ b.hom.app t) ≫ e.hom.app t = K.map (a.hom.app t) := by
      simp [e]
    have h := T.comm_of_pairs K (B.obj t) ((FusionCenter.mapEquivalence K).obj (A.obj t))
      (e.hom.app t) (fun x => FusionCenter.compare_crosses (U) K V i (σ t x) (A.obj t) (B.obj t)
        (a.hom.app t) (b.app t) (e.hom.app t) q (ha t x) (hb t x)) S
    have r := congrArg (· ≫ μ K S (A.obj t).1) h
    erw [FusionCenter.mapEquivalence_crossing K (A.obj t) S, assoc, assoc, assoc,
      Functor.Monoidal.δ_μ, comp_id, assoc] at r
    exact r

end RelativeDeligneTensorProduct
end CatLib
