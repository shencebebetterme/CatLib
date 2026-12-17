/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:23:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularModuleFunctors
public import CatLib.TensorCategory.Module.FullCenterAlgebra

/-! # Central families on a module category

A map from a central object to the center of a module category acts on
each module `m` by `Z ⊙ m → m`. The action on `x ⊙ m` moves `Z` past `x`
using its half-braiding. See Davydov, *Centre of an algebra*, §§5–6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M] [MonoidalLeftAction C M]
  {N : Type*} [Category* N] [MonoidalLeftAction C N]

/-- The half-braiding gives `Z ⊙ (x ⊙ m) ≅ x ⊙ (Z ⊙ m)`. -/
def centralActionIso (Z : Center C) (x : C) (m : M) : Z.1 ⊙ₗ x ⊙ₗ m ≅ x ⊙ₗ Z.1 ⊙ₗ m :=
  (αₗ Z.1 x m).symm ≪≫ (actionRight C m).mapIso (Z.2.β x) ≪≫ αₗ x Z.1 m

/-- The central action commutes with a module functor's lineator. -/
@[reassoc] theorem centralActionIso_lineator (Z : Center C) (x : C) (F : M ⥤ N) [F.LaxLeftLinear C] (m : M) :
    (centralActionIso Z x (F.obj m)).hom ≫ x ⊴ₗ μₗ F Z.1 m ≫ μₗ F x (Z.1 ⊙ₗ m) =
      Z.1 ⊴ₗ μₗ F x m ≫ μₗ F Z.1 (x ⊙ₗ m) ≫ F.map (centralActionIso Z x m).hom := by
  simp only [centralActionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, μₗ_associativity_inv_assoc]
  change (αₗ Z.1 x _).inv ≫ (Z.2.β x).hom ⊵ₗ _ ≫ _ =
    (αₗ Z.1 x _).inv ≫ μₗ F _ m ≫ F.map ((Z.2.β x).hom ⊵ₗ m) ≫ _
  rw [← μₗ_associativity F x Z.1, μₗ_naturality_left_assoc]

variable (M)
/-- A natural family `φ_m : Z ⊙ m → m` whose value on `x ⊙ m` is obtained by
crossing `Z` past `x` and applying `x ⊙ φ_m`. -/
structure ModuleCentralFamily (Z : Center C) where
  transformation : actionLeft M Z.1 ⟶ 𝟭 M
  compatible (x : C) (m : M) : transformation.app (x ⊙ₗ m) =
    (centralActionIso Z x m).hom ≫ x ⊴ₗ transformation.app m

namespace ModuleCentralFamily
variable {M} {Z : Center C}

@[ext] theorem ext {s t : ModuleCentralFamily M Z}
    (h : ∀ m, s.transformation.app m = t.transformation.app m) : s = t := by
  cases s; cases t; congr 1; exact NatTrans.ext (funext h)

/-- A fully faithful module functor pulls a central family back to its source,
characterized by `μ_{Z,m} ≫ F(φ_m) = ψ_{F(m)}`. -/
def pull (F : M ⥤ N) [F.LeftLinear C] [F.Full] [F.Faithful] (s : ModuleCentralFamily N Z) :
    ModuleCentralFamily M Z := by
  let app (m : M) := F.preimage ((μₗIso F Z.1 m).inv ≫ s.transformation.app (F.obj m))
  have w (m : M) : μₗ F Z.1 m ≫ F.map (app m) = s.transformation.app (F.obj m) := by
    rw [show F.map (app m) = _ from F.map_preimage _]
    exact (μₗIso F Z.1 m).hom_inv_id_assoc _
  refine ⟨{app := app, naturality := ?_}, ?_⟩
  · intro m n f
    apply F.map_injective
    apply (cancel_epi (μₗ F Z.1 m)).mp
    change _ ≫ F.map (Z.1 ⊴ₗ f ≫ app n) = _ ≫ F.map (app m ≫ f)
    rw [Functor.map_comp, Functor.map_comp, ← μₗ_naturality_right_assoc, w, reassoc_of% w]
    exact s.transformation.naturality (F.map f)
  · intro x m
    apply F.map_injective
    apply (cancel_epi (μₗ F Z.1 (x ⊙ₗ m))).mp
    apply (cancel_epi (Z.1 ⊴ₗ μₗ F x m)).mp
    change _ ≫ μₗ F Z.1 (x ⊙ₗ m) ≫ F.map (app (x ⊙ₗ m)) = _ ≫ _ ≫ F.map (_ ≫ x ⊴ₗ app m)
    rw [w, Functor.map_comp, ← centralActionIso_lineator_assoc, ← μₗ_naturality_right,
      ← actionHomRight_comp_assoc, w]
    exact (s.transformation.naturality (μₗ F x m)).trans (by
      rw [s.compatible, Category.assoc]; rfl)

@[reassoc] theorem lineator_pull (F : M ⥤ N) [F.LeftLinear C] [F.Full] [F.Faithful]
    (s : ModuleCentralFamily N Z) (m : M) :
    μₗ F Z.1 m ≫ F.map ((pull F s).transformation.app m) = s.transformation.app (F.obj m) := by
  change μₗ F Z.1 m ≫ F.map (F.preimage _) = _
  rw [F.map_preimage]
  exact (μₗIso F Z.1 m).hom_inv_id_assoc _

@[reassoc] theorem centralActionIso_naturality (Z : Center C) (x : C) {m n : M} (f : m ⟶ n) :
    Z.1 ⊴ₗ x ⊴ₗ f ≫ (centralActionIso Z x n).hom =
      (centralActionIso Z x m).hom ≫ x ⊴ₗ Z.1 ⊴ₗ f := by
  have l := actionAssocIso_inv_naturality (𝟙 Z.1) (𝟙 x) f
  have r := actionAssocIso_hom_naturality (𝟙 x) (𝟙 Z.1) f
  simp only [id_tensorHom_id, id_actionHom] at l r
  change _ ≫ (αₗ _ _ _).inv ≫ (Z.2.β x).hom ⊵ₗ n ≫ (αₗ _ _ _).hom = _
  rw [reassoc_of% l, action_exchange_assoc, r]
  simp only [centralActionIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rfl

/-- Compatibility at a module `n` transfers across any isomorphism `n ≅ n'`. -/
theorem compatible_of_iso {s : actionLeft N Z.1 ⟶ 𝟭 N} {n n' : N} (e : n ≅ n')
    (x : C) (h : s.app (x ⊙ₗ n) = (centralActionIso Z x n).hom ≫ x ⊴ₗ s.app n) :
    s.app (x ⊙ₗ n') = (centralActionIso Z x n').hom ≫ x ⊴ₗ s.app n' := by
  apply (cancel_epi (Z.1 ⊴ₗ x ⊴ₗ e.hom)).mp
  change (actionLeft N Z.1).map (x ⊴ₗ e.hom) ≫ s.app _ = _
  rw [s.naturality, h, Category.assoc, centralActionIso_naturality_assoc]
  change _ ≫ x ⊴ₗ s.app n ≫ x ⊴ₗ e.hom = _ ≫ x ⊴ₗ (Z.1 ⊴ₗ e.hom) ≫ x ⊴ₗ s.app n'
  rw [← actionHomRight_comp, ← actionHomRight_comp]
  exact congrArg (fun g => (centralActionIso Z x n).hom ≫ x ⊴ₗ g) (s.naturality e.hom).symm

/-- A module equivalence identifies the central families on both module
categories, with comparison determined by `ψ_{Fm} = F(φ_m) ∘ μ_{Z,m}`. -/
def pullEquiv (F : M ⥤ N) [F.LeftLinear C] [F.IsEquivalence] :
    ModuleCentralFamily N Z ≃ ModuleCentralFamily M Z := by
  let W := (Functor.whiskeringLeft M N N).obj F
  apply Equiv.ofBijective (pull F)
  constructor
  · intro s t eq
    apply ext
    intro n
    have wh : W.map s.transformation = W.map t.transformation := by
      ext m
      exact (lineator_pull F s m).symm.trans (eq ▸ lineator_pull F t m)
    exact NatTrans.congr_app (W.map_injective wh) n
  · intro t
    let a : F ⋙ actionLeft N Z.1 ⟶ F ⋙ 𝟭 N := {
      app m := μₗ F Z.1 m ≫ F.map (t.transformation.app m)
      naturality {m n} f := by
        change Z.1 ⊴ₗ F.map f ≫ _ = (_ ≫ _) ≫ F.map f
        rw [μₗ_naturality_right_assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
        exact congrArg (fun g => μₗ F Z.1 m ≫ F.map g) (t.transformation.naturality f) }
    let s : actionLeft N Z.1 ⟶ 𝟭 N := W.preimage a
    have w (m : M) : s.app (F.obj m) = μₗ F Z.1 m ≫ F.map (t.transformation.app m) :=
      NatTrans.congr_app (W.map_preimage a) m
    have compat (x : C) (m : M) : s.app (x ⊙ₗ F.obj m) =
        (centralActionIso Z x (F.obj m)).hom ≫ x ⊴ₗ s.app (F.obj m) := by
      apply (cancel_mono (μₗ F x m)).mp
      change s.app _ ≫ (𝟭 N).map (μₗ F x m) = _
      rw [← s.naturality, w, t.compatible, F.map_comp, w, Category.assoc, actionHomRight_comp,
        Category.assoc]
      erw [μₗ_naturality_right F x (t.transformation.app m), ← centralActionIso_lineator_assoc]
      rfl
    refine ⟨⟨s, fun x n => compatible_of_iso (F.objObjPreimageIso n) x (compat x _)⟩, ?_⟩
    apply ext
    intro m
    apply F.map_injective
    apply (cancel_epi (μₗ F Z.1 m)).mp
    exact (lineator_pull F _ m).trans (w m)

end ModuleCentralFamily
end CatLib
