/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:53:51 +08:00
-/
module

public import CatLib.TwoCategory.Local.TwoVect.Transport
public import CatLib.TwoCategory.Condensation.Basic

/-! # Descending the holonomy across a 2-condensation

Suppose `G ⋙ F` admits the identity as a retract. The holonomy
on the image of `F` extends by the retract. Its image under `G`
is determined by the lineator if `F ⋙ G` preserves the original
holonomy. Faithfulness of `G` then detects every coherence law.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.ActionIso

open CategoryTheory MonoidalCategory MonoidalLeftAction
open CategoryTheory.Functor.LaxLeftLinear CategoryTheory.Functor.LeftLinear
open scoped MonoidalLeftAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

variable {M N C : Type*} [Category* M] [Category* N] [Category* C]
  [MonoidalCategory C] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  {F : M ⥤ N} {G : N ⥤ M} [F.LeftLinear C] [G.LeftLinear C]
  (r : Retract (𝟭 N) (G ⋙ F)) (s : ActionIso C M)

/-- The return functor in a 2-condensation is faithful. -/
theorem return_faithful (r : Retract (𝟭 N) (G ⋙ F)) : G.Faithful where
  map_injective {x y} {f g} h := by
    have recov (a : x ⟶ y) : r.i.app x ≫ F.map (G.map a) ≫ r.r.app y = a := by
      have e : r.i.app x ≫ F.map (G.map a) = a ≫ r.i.app y := (r.i.naturality a).symm
      erw [← Category.assoc, e, Category.assoc, show r.i.app y ≫ r.r.app y = 𝟙 _ from
        congrArg (fun f => f.app y) r.retract, Category.comp_id]
    exact (recov f).symm.trans (by rw [h, recov])

/-- Holonomy at an object of the form `F m`. -/
def onImage (F : M ⥤ N) [F.LeftLinear C] (X : C) (m : M) :
    X ⊙ₗ F.obj m ⟶ X ⊙ₗ F.obj m :=
  μₗ F X m ≫ F.map (s.hom.app (X,m)) ≫ (μₗIso F X m).inv

/-- Use the given retraction, without choosing a splitting of any other idempotent. -/
def component (X : C) (n : N) : X ⊙ₗ n ⟶ X ⊙ₗ n :=
  X ⊴ₗ r.i.app n ≫ onImage s F X (G.obj n) ≫ X ⊴ₗ r.r.app n

/-- Locality of the composite in expanded lineator coordinates. -/
def Compatible (F : M ⥤ N) (G : N ⥤ M) [F.LeftLinear C] [G.LeftLinear C] : Prop :=
  ∀ (X : C) (m : M), s.hom.app (X, G.obj (F.obj m)) ≫ μₗ G X (F.obj m) ≫ G.map (μₗ F X m) =
    (μₗ G X (F.obj m) ≫ G.map (μₗ F X m)) ≫ G.map (F.map (s.hom.app (X,m)))

variable (h : Compatible s F G)
include h

theorem onImage_map (X : C) (m : M) :
    μₗ G X (F.obj m) ≫ G.map (onImage s F X m) =
      s.hom.app (X, G.obj (F.obj m)) ≫ μₗ G X (F.obj m) := by
  apply (cancel_mono (G.map (μₗ F X m))).mp
  erw [Category.assoc, ← G.map_comp, onImage, Category.assoc, Category.assoc,
    show (μₗIso F X m).inv ≫ μₗ F X m = 𝟙 _ from (μₗIso F X m).inv_hom_id,
    Category.comp_id, G.map_comp, Category.assoc, h, Category.assoc]

theorem component_map (X : C) (n : N) :
    μₗ G X n ≫ G.map (component r s X n) = s.hom.app (X,G.obj n) ≫ μₗ G X n := by
  have e := s.hom.naturality (𝟙 X ×ₘ G.map (r.i.app n))
  change (𝟙 X ⊵ₗ _ ≫ X ⊴ₗ G.map (r.i.app n)) ≫ s.hom.app (X, G.obj (F.obj (G.obj n))) =
    s.hom.app (X,G.obj n) ≫ 𝟙 X ⊵ₗ _ ≫ X ⊴ₗ G.map (r.i.app n) at e
  simp only [id_actionHomLeft, Category.id_comp] at e
  erw [Category.id_comp] at e
  have t : r.i.app n ≫ r.r.app n = 𝟙 _ := congrArg (fun f => f.app n) r.retract
  unfold component
  erw [G.map_comp, G.map_comp, ← Category.assoc, ← μₗ_naturality_right,
    Category.assoc, ← Category.assoc (μₗ G _ _), onImage_map s h, Category.assoc,
    ← Category.assoc, e, Category.assoc, ← μₗ_naturality_right,
    ← Category.assoc (X ⊴ₗ _), ← actionHomRight_comp, ← G.map_comp, t, G.map_id,
    actionHomRight_id, Category.id_comp]

omit h in
def conjugate (G : N ⥤ M) [G.LeftLinear C] : actionPairs C N ⋙ G ≅ actionPairs C N ⋙ G :=
  (pairLineator C G).symm ≪≫ Functor.isoWhiskerLeft ((𝟭 C).prod G) s ≪≫ pairLineator C G

theorem map_component (p : C × N) :
    G.map (component r s p.1 p.2) = (conjugate s G).hom.app p := by
  apply (cancel_epi (μₗ G p.1 p.2)).mp
  refine (component_map r s h _ _).trans ?_
  exact ((μₗIso G p.1 p.2).hom_inv_id_assoc _).symm

omit h in
/-- A return functor reflects isomorphisms even without abelian hypotheses. -/
theorem return_reflects (r : Retract (𝟭 N) (G ⋙ F)) : G.ReflectsIsomorphisms where
  reflects {x y} f iso := by
    have i : f ≫ r.i.app y = r.i.app x ≫ F.map (G.map f) := r.i.naturality f
    have p : r.r.app x ≫ f = F.map (G.map f) ≫ r.r.app y := (r.r.naturality f).symm
    refine ⟨⟨r.i.app y ≫ F.map (inv (G.map f)) ≫ r.r.app x, ?_, ?_⟩⟩
    · erw [← Category.assoc, i, Category.assoc, ← Category.assoc (F.map _),
        ← F.map_comp, IsIso.hom_inv_id, F.map_id, Category.id_comp]
      exact congrArg (fun t => t.app x) r.retract
    · erw [Category.assoc, Category.assoc, p, ← Category.assoc (F.map _),
        ← F.map_comp, IsIso.inv_hom_id, F.map_id, Category.id_comp]
      exact congrArg (fun t => t.app y) r.retract

/-- The descended natural isomorphism. -/
def descend (h : Compatible s F G) : ActionIso C N := by
  let := return_faithful r
  let := return_reflects r
  have iso (p : C × N) : IsIso (component r s p.1 p.2) := by
    have : IsIso (G.map (component r s p.1 p.2)) := by rw [map_component r s h p]; infer_instance
    exact isIso_of_reflects_iso _ G
  refine NatIso.ofComponents (fun p => asIso (component r s p.1 p.2)) ?_
  intro p q f
  apply G.map_injective
  change G.map (_ ≫ component r s q.1 q.2) = G.map (component r s p.1 p.2 ≫ _)
  rw [G.map_comp, G.map_comp, map_component r s h q, map_component r s h p]
  exact (conjugate s G).hom.naturality f

variable [BraidedCategory C]

/-- Both braiding equations and the normalization descend. -/
theorem descend_laws (laws : s.BraidingLaws) : (descend r s h).BraidingLaws := by
  let := return_faithful r
  exact laws_of_faithful s _ (component_map r s h) laws

end CatLib.TwoCategory.TwoVect.ActionIso
