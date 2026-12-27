/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeTransfer
public import CatLib.TensorCategory.Module.ActionProbe
public import CatLib.TensorCategory.Module.Transformation
public import CatLib.TensorCategory.Module.ModuleFunctors

/-! # Classifying module maps by natural families

Suppose that W represents the translates of a family X(i) by a rigid
action. Its module transformations W ⋙ S → G are classified by natural
families S(X(i)) → G(X(i)). This includes both orders of the outer
actions and the case of a single generator.

Adapted from quantum-topology R964 (4934c65),
`KongZheng.General.FreeFamily`, for CatLib's linear right exact functors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe v u
variable {k : Type*} [Field k] {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
    {I : Type*} [Category* I]
    (C : Type*) [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]

/-- The two-variable orbit functor for an indexed family. -/
def orbitFamily (X : I ⥤ M) : C × I ⥤ M :=
  (𝟭 C).prod X ⋙ Functor.uncurry.obj (curriedAction C M)

variable {C} {X : I ⥤ M} [MonoidalLeftAction C N]
    {W : M ⥤ M} {hw : rightExactLinear k M M W} [W.LeftLinear C]
    {e : orbitFamily C X ⟶ orbitFamily C X ⋙ W} {u₀ : ∀ i, X.obj i ⟶ W.obj (X.obj i)}
    {S G : M ⥤ N} [S.LeftLinear C] [G.LeftLinear C]

/-- Translate a natural family using the two lineators. -/
def orbitExtension (C : Type*) [Category* C] [MonoidalCategory C]
    [MonoidalLeftAction C M] [MonoidalLeftAction C N] [S.LeftLinear C] [G.LeftLinear C]
    (t : X ⋙ S ⟶ X ⋙ G) : orbitFamily C X ⋙ S ⟶ orbitFamily C X ⋙ G where
  app p := δₗ S p.1 (X.obj p.2) ≫ p.1 ⊴ₗ t.app p.2 ≫ μₗ G p.1 _
  naturality {p q} f := by
    have h : S.map (X.map f.2) ≫ t.app q.2 = t.app p.2 ≫ G.map (X.map f.2) := t.naturality _
    change S.map (f.1 ⊵ₗ _ ≫ q.1 ⊴ₗ X.map f.2) ≫ _ = _ ≫ G.map (f.1 ⊵ₗ _ ≫ q.1 ⊴ₗ X.map f.2)
    rw [S.map_comp, G.map_comp, Category.assoc, δₗ_naturality_right_assoc,
      ← actionHomRight_comp_assoc, h, actionHomRight_comp_assoc, μₗ_naturality_right,
      δₗ_naturality_left_assoc, ← action_exchange_assoc]
    dsimp only [Functor.comp_obj]
    rw [μₗ_naturality_left_assoc]
    simp only [Category.assoc]

theorem IsRightExactProbe.existsUnique_family
    (h : IsRightExactProbe.{v,u} (orbitFamily C X) ⟨W,hw⟩ e)
    (he : ∀ c i, e.app (c,i) = c ⊴ₗ u₀ i ≫ μₗ W c (X.obj i))
    (hM : ∀ c : C, rightExactLinear k M M (actionLeft M c))
    (hN : ∀ c : C, rightExactLinear k N N (actionLeft N c))
    (hs : rightExactLinear k M N S) (hg : rightExactLinear k M N G)
    (t : X ⋙ S ⟶ X ⋙ G) :
    ∃! η : W ⋙ S ⟶ G, (∀ (c : C) (m : M), δₗ S c (W.obj m) ≫ c ⊴ₗ η.app m =
      S.map (μₗ W c m) ≫ η.app (c ⊙ₗ m) ≫ δₗ G c m) ∧
      ∀ i, S.map (u₀ i) ≫ η.app (X.obj i) = t.app i := by
  obtain ⟨η, eq, uniq⟩ := h ⟨_,hs⟩ ⟨_,hg⟩ (orbitExtension C t)
  change W ⋙ S ⟶ G at η
  have hn {x y : M} (f : x ⟶ y) : S.map (W.map f) ≫ η.app y = η.app x ≫ G.map f :=
    η.naturality f
  have hη (a : C) (i : I) : S.map (e.app (a,i)) ≫ η.app (a ⊙ₗ X.obj i) =
      δₗ S a _ ≫ a ⊴ₗ t.app i ≫ μₗ G a _ := eq (a,i)
  refine ⟨η, ⟨fun c m => ?_, fun i => ?_⟩, ?_⟩
  · have n₁ : ∀ {m m' : M} (f : m ⟶ m'), S.map (c ⊴ₗ W.map f) ≫
        δₗ S c (W.obj m') ≫ c ⊴ₗ η.app m' =
          (δₗ S c (W.obj m) ≫ c ⊴ₗ η.app m) ≫ c ⊴ₗ G.map f := fun f => by
      rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, hn,
        MonoidalLeftAction.actionHomRight_comp, Category.assoc]
    have n₂ : ∀ {m m' : M} (f : m ⟶ m'), S.map (c ⊴ₗ W.map f) ≫
        S.map (μₗ W c m') ≫ η.app (c ⊙ₗ m') ≫ δₗ G c m' =
          (S.map (μₗ W c m) ≫ η.app (c ⊙ₗ m) ≫ δₗ G c m) ≫ c ⊴ₗ G.map f := fun f => by
      rw [← S.map_comp_assoc, μₗ_naturality_right, S.map_comp_assoc, reassoc_of% (hn (c ⊴ₗ f)),
        δₗ_naturality_right]
      simp only [Category.assoc]
    have left_translate (a : C) (i : I) :
        c ⊴ₗ e.app (a,i) ≫ μₗ W c (a ⊙ₗ X.obj i) =
          (αₗ c a (X.obj i)).inv ≫ e.app (c ⊗ a,i) ≫ W.map (αₗ c a (X.obj i)).hom := by
      rw [he, he]
      simp
    have n₃ : ∀ (a : C) (b : I), S.map (c ⊴ₗ e.app (a,b)) ≫
        δₗ S c (W.obj (a ⊙ₗ (X.obj b))) ≫ c ⊴ₗ η.app (a ⊙ₗ (X.obj b)) =
      S.map (c ⊴ₗ e.app (a,b)) ≫ S.map (μₗ W c (a ⊙ₗ (X.obj b))) ≫
        η.app (c ⊙ₗ (a ⊙ₗ (X.obj b))) ≫ δₗ G c (a ⊙ₗ (X.obj b)) := fun a b => by
      erw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, hη,
        ← S.map_comp_assoc, left_translate, S.map_comp, S.map_comp, Category.assoc, Category.assoc,
        reassoc_of% (hn (αₗ c a (X.obj b)).hom), reassoc_of% (hη (c ⊗ a) b)]
      simp
      rfl
    refine NatTrans.congr_app (h.hom_ext ⟨_,rightExactLinear_comp k N (hM c) hs⟩
      ⟨_,rightExactLinear_comp k N hg (hN c)⟩
      ⟨fun m => δₗ S c (W.obj m) ≫ c ⊴ₗ η.app m, fun _ _ f => n₁ f⟩
      ⟨fun m => S.map (μₗ W c m) ≫ η.app (c ⊙ₗ m) ≫ δₗ G c m, fun _ _ f => n₂ f⟩
      (fun x => n₃ x.1 x.2)) m
  · have unit : e.app (𝟙_ C,i) ≫ W.map (λₗ (X.obj i)).hom = (λₗ (X.obj i)).hom ≫ u₀ i := by
      rw [he, Category.assoc, ← μₗ_unitality, actionUnitIso_hom_naturality]
    have a := hη (𝟙_ C) i =≫ G.map (λₗ (X.obj i)).hom
    rw [Category.assoc, ← hn, ← S.map_comp_assoc, unit, S.map_comp, Category.assoc,
      Category.assoc, Category.assoc, ← μₗ_unitality,
      ← actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc, cancel_epi] at a
    exact a
  · intro θ hθ
    apply uniq
    rintro ⟨a,i⟩
    change S.map (e.app (a,i)) ≫ θ.app (a ⊙ₗ X.obj i) =
      δₗ S a (X.obj i) ≫ a ⊴ₗ t.app i ≫ μₗ G a (X.obj i)
    rw [he, S.map_comp, Category.assoc, ← cancel_mono (δₗ G a (X.obj i))]
    simp only [Functor.comp_obj, Category.assoc, μₗ_comp_δₗ, Category.comp_id]
    rw [← hθ.1, δₗ_naturality_right_assoc, ← actionHomRight_comp, hθ.2]

/-- Coordinates may be changed before classifying the module maps. -/
theorem IsRightExactProbe.linear_after_transfer
    {J : Type*} [Category* J] {R : J ⥤ M} {d : R ⟶ R ⋙ W}
    (h : IsRightExactProbe.{v,u} R ⟨W,hw⟩ d)
    (F : C × I ⥤ J) [F.IsEquivalence] (p : orbitFamily C X ≅ F ⋙ R)
    (he : ∀ c i, p.hom.app (c,i) ≫ d.app (F.obj (c,i)) =
      c ⊴ₗ u₀ i ≫ μₗ W c (X.obj i) ≫ W.map (p.hom.app (c,i)))
    (hM : ∀ c : C, rightExactLinear k M M (actionLeft M c))
    (hN : ∀ c : C, rightExactLinear k N N (actionLeft N c))
    (hs : rightExactLinear k M N S) (hg : rightExactLinear k M N G)
    (t : X ⋙ S ⟶ X ⋙ G) :
    ∃! η : W ⋙ S ⟶ G, (∀ (c : C) (m : M), δₗ S c (W.obj m) ≫ c ⊴ₗ η.app m =
      S.map (μₗ W c m) ≫ η.app (c ⊙ₗ m) ≫ δₗ G c m) ∧
      ∀ i, S.map (u₀ i) ≫ η.app (X.obj i) = t.app i := by
  let e : orbitFamily C X ⟶ orbitFamily C X ⋙ W :=
    p.hom ≫ Functor.whiskerLeft F d ≫ Functor.whiskerRight p.inv W
  have h' : IsRightExactProbe.{v,u} (orbitFamily C X) ⟨W,hw⟩ e :=
    h.transfer F p (fun j => by
      change _ = (p.hom.app j ≫ d.app (F.obj j) ≫ W.map (p.inv.app j)) ≫ W.map _
      erw [Category.assoc, Category.assoc, ← W.map_comp, Iso.inv_hom_id_app, W.map_id,
        Category.comp_id])
  refine h'.existsUnique_family (u₀ := u₀) ?_ hM hN hs hg t
  intro c i
  change p.hom.app (c,i) ≫ d.app (F.obj (c,i)) ≫ W.map (p.inv.app (c,i)) = _
  erw [← Category.assoc, he, Category.assoc, Category.assoc, ← W.map_comp,
    Iso.hom_inv_id_app, W.map_id, Category.comp_id]

end CatLib
