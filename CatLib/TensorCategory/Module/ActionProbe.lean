/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:35:14 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.BilinearProbe
public import CatLib.TensorCategory.Module.RigidLineator

/-! # The lineator of an action probe

Translate the universal family by c and use its universal property to
construct the lax lineator. Rigidity upgrades it to a module functor.

Adapted from quantum-topology R964 (4934c65),
`KongZheng.General.FreeModuleFunctor`, for CatLib's linear right exact functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsRightExactProbe
open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe v u
variable {k : Type*} [Field k] {M : Type u} [Category.{v} M] [Abelian M] [Linear k M]
    {C : Type*} [Category* C] [MonoidalCategory C] [MonoidalLeftAction C M]
    {W : M ⥤ M} {hw : rightExactLinear k M M W}
    {m₀ : M} {e : actionRight C m₀ ⟶ actionRight C m₀ ⋙ W}

theorem exists_leftLinear [RightRigidCategory C]
    (h : IsRightExactProbe.{v,u} (actionRight C m₀) ⟨W,hw⟩ e)
    (hM : ∀ c : C, rightExactLinear k M M (actionLeft M c)) :
    ∃ (_ : W.LeftLinear C) (f : m₀ ⟶ W.obj m₀), ∀ c, e.app c = c ⊴ₗ f ≫ μₗ W c m₀ := by
  let u (c : C) : c ⊙ₗ m₀ ⟶ W.obj (c ⊙ₗ m₀) := e.app c
  have naturality {x y : C} (f : x ⟶ y) : f ⊵ₗ m₀ ≫ u y = u x ≫ W.map (f ⊵ₗ m₀) :=
    e.naturality f
  have hα : ∀ (c : C) {x y : C} (f : x ⟶ y) (m : M),
      c ⊴ₗ f ⊵ₗ m ≫ (αₗ c y m).inv = (αₗ c x m).inv ≫ (c ◁ f) ⊵ₗ m := fun c x y f m => by simp
  have hα' : ∀ (c : C) {x y : C} (f : x ⟶ y) (m : M),
      (c ◁ f) ⊵ₗ m ≫ (αₗ c y m).hom = (αₗ c x m).hom ≫ c ⊴ₗ f ⊵ₗ m := fun c x y f m => by simp
  have hs : ∀ (c : C) {x y : C} (f : x ⟶ y),
      c ⊴ₗ f ⊵ₗ m₀ ≫ (αₗ c y m₀).inv ≫ u (c ⊗ y) ≫ W.map (αₗ c y m₀).hom =
        ((αₗ c x m₀).inv ≫ u (c ⊗ x) ≫ W.map (αₗ c x m₀).hom) ≫ W.map (c ⊴ₗ f ⊵ₗ m₀) := by
    intro c x y f
    rw [reassoc_of% hα c f m₀, reassoc_of% (naturality (c ◁ f)), ← W.map_comp, hα',
      W.map_comp]
    simp only [Category.assoc]
  obtain ⟨μ, hn, hμ⟩ : ∃ μ : ∀ (c : C) (m : M), c ⊙ₗ W.obj m ⟶ W.obj (c ⊙ₗ m),
      (∀ (c : C) {m m' : M} (f : m ⟶ m'), c ⊴ₗ W.map f ≫ μ c m' = μ c m ≫ W.map (c ⊴ₗ f)) ∧
        ∀ c c' : C, c ⊴ₗ u c' ≫ μ c (c' ⊙ₗ m₀) =
          (αₗ c c' m₀).inv ≫ u (c ⊗ c') ≫ W.map (αₗ c c' m₀).hom := by
    choose μ hμ using fun c : C =>
      (h ⟨_,hM c⟩ ⟨_,rightExactLinear_comp k M (hM c) hw⟩
        ⟨fun x => (αₗ c x m₀).inv ≫ u (c ⊗ x) ≫ W.map (αₗ c x m₀).hom,
          fun _ _ f => hs c f⟩).exists
    exact ⟨fun c => (μ c).app, fun c _ _ f => (μ c).naturality f, hμ⟩
  have ext : ∀ (c : C) (G : M ⥤ M) (_ : rightExactLinear k M M G) (e e' : ∀ m, c ⊙ₗ W.obj m ⟶ G.obj m),
      (∀ {m m' : M} (f : m ⟶ m'), c ⊴ₗ W.map f ≫ e m' = e m ≫ G.map f) →
      (∀ {m m' : M} (f : m ⟶ m'), c ⊴ₗ W.map f ≫ e' m' = e' m ≫ G.map f) →
      (∀ x, c ⊴ₗ u x ≫ e (x ⊙ₗ m₀) = c ⊴ₗ u x ≫ e' (x ⊙ₗ m₀)) → ∀ m, e m = e' m :=
    fun c G g e e' he he' H m => NatTrans.congr_app
      (h.hom_ext ⟨_,hM c⟩ ⟨G,g⟩ ⟨e, fun _ _ f => he f⟩ ⟨e', fun _ _ f => he' f⟩ H) m
  have left : ∀ {c c' : C} (f : c ⟶ c') (m : M),
      f ⊵ₗ W.obj m ≫ μ c' m = μ c m ≫ W.map (f ⊵ₗ m) := by
    intro c c' f m
    have n₁ : ∀ {m m' : M} (g : m ⟶ m'), c ⊴ₗ W.map g ≫ f ⊵ₗ W.obj m' ≫ μ c' m' =
        (f ⊵ₗ W.obj m ≫ μ c' m) ≫ W.map (c' ⊴ₗ g) := fun g => by
      rw [action_exchange_assoc, hn, Category.assoc]
    have n₂ : ∀ {m m' : M} (g : m ⟶ m'), c ⊴ₗ W.map g ≫ μ c m' ≫ W.map (f ⊵ₗ m') =
        (μ c m ≫ W.map (f ⊵ₗ m)) ≫ W.map (c' ⊴ₗ g) := fun g => by
      rw [reassoc_of% (hn c g), ← W.map_comp, action_exchange, Category.assoc, W.map_comp]
    have n₃ : ∀ x : C, c ⊴ₗ u x ≫ f ⊵ₗ W.obj (x ⊙ₗ m₀) ≫ μ c' (x ⊙ₗ m₀) =
        c ⊴ₗ u x ≫ μ c (x ⊙ₗ m₀) ≫ W.map (f ⊵ₗ (x ⊙ₗ m₀)) := fun x => by
      rw [action_exchange_assoc, hμ, reassoc_of% (hμ c x), ← W.map_comp]
      have e₁ : f ⊵ₗ (x ⊙ₗ m₀) ≫ (αₗ c' x m₀).inv = (αₗ c x m₀).inv ≫ (f ▷ x) ⊵ₗ m₀ := by simp
      have e₂ : (αₗ c x m₀).hom ≫ f ⊵ₗ (x ⊙ₗ m₀) = (f ▷ x) ⊵ₗ m₀ ≫ (αₗ c' x m₀).hom := by simp
      rw [reassoc_of% e₁, reassoc_of% (naturality (f ▷ x)), e₂, W.map_comp]
    exact ext c (actionLeft M c' ⋙ W) (rightExactLinear_comp k M (hM c') hw) _ _ n₁ n₂ n₃ m
  have assoc : ∀ (c c' : C) (m : M), μ (c ⊗ c') m ≫ W.map (αₗ c c' m).hom =
      (αₗ c c' (W.obj m)).hom ≫ c ⊴ₗ μ c' m ≫ μ c (c' ⊙ₗ m) := by
    intro c c' m
    have n₁ : ∀ {m m' : M} (g : m ⟶ m'),
        (c ⊗ c') ⊴ₗ W.map g ≫ μ (c ⊗ c') m' ≫ W.map (αₗ c c' m').hom =
          (μ (c ⊗ c') m ≫ W.map (αₗ c c' m).hom) ≫ W.map (c ⊴ₗ c' ⊴ₗ g) := fun g => by
      rw [reassoc_of% (hn (c ⊗ c') g), Category.assoc, ← W.map_comp, ← W.map_comp]
      simp
    have n₂ : ∀ {m m' : M} (g : m ⟶ m'),
        (c ⊗ c') ⊴ₗ W.map g ≫ (αₗ c c' (W.obj m')).hom ≫ c ⊴ₗ μ c' m' ≫ μ c (c' ⊙ₗ m') =
          ((αₗ c c' (W.obj m)).hom ≫ c ⊴ₗ μ c' m ≫ μ c (c' ⊙ₗ m)) ≫ W.map (c ⊴ₗ c' ⊴ₗ g) :=
      fun {m m'} g => by
        rw [tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hn,
          actionHomRight_comp_assoc, hn]
        simp only [Category.assoc]
    have n₃ : ∀ x : C, (c ⊗ c') ⊴ₗ u x ≫ μ (c ⊗ c') (x ⊙ₗ m₀) ≫ W.map (αₗ c c' (x ⊙ₗ m₀)).hom =
        (c ⊗ c') ⊴ₗ u x ≫ (αₗ c c' (W.obj (x ⊙ₗ m₀))).hom ≫ c ⊴ₗ μ c' (x ⊙ₗ m₀) ≫
          μ c (c' ⊙ₗ (x ⊙ₗ m₀)) := fun x => by
      rw [reassoc_of% (hμ (c ⊗ c') x), ← W.map_comp, ← associator_actionHom,
        tensor_actionHomRight_assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, hμ,
        actionHomRight_comp_assoc, actionHomRight_comp_assoc, hn, reassoc_of% (hμ c (c' ⊗ x)),
        W.map_comp, ← reassoc_of% (naturality (α_ c c' x).hom), W.map_comp]
      have e : (αₗ (c ⊗ c') x m₀).inv ≫ (α_ c c' x).hom ⊵ₗ m₀ =
          (αₗ c c' (x ⊙ₗ m₀)).hom ≫ c ⊴ₗ (αₗ c' x m₀).inv ≫ (αₗ c (c' ⊗ x) m₀).inv := by
        rw [Iso.inv_comp_eq, ← associator_actionHom_assoc]
        simp
      rw [reassoc_of% e]
    exact ext (c ⊗ c') (actionLeft M c' ⋙ actionLeft M c ⋙ W)
      (rightExactLinear_comp k M (hM c') (rightExactLinear_comp k M (hM c) hw)) _ _ n₁ n₂ n₃ m
  have unit : ∀ m : M, (λₗ (W.obj m)).hom = μ (𝟙_ C) m ≫ W.map (λₗ m).hom := by
    intro m
    have n₁ : ∀ {m m' : M} (g : m ⟶ m'), (𝟙_ C) ⊴ₗ W.map g ≫ (λₗ (W.obj m')).hom =
        (λₗ (W.obj m)).hom ≫ W.map g := fun g => (actionUnitIso_hom_naturality _).symm
    have n₂ : ∀ {m m' : M} (g : m ⟶ m'), (𝟙_ C) ⊴ₗ W.map g ≫ μ (𝟙_ C) m' ≫ W.map (λₗ m').hom =
        (μ (𝟙_ C) m ≫ W.map (λₗ m).hom) ≫ W.map g := fun g => by
      rw [reassoc_of% (hn (𝟙_ C) g), ← W.map_comp, ← actionUnitIso_hom_naturality, W.map_comp,
        Category.assoc]
    have n₃ : ∀ x : C, (𝟙_ C) ⊴ₗ u x ≫ (λₗ (W.obj (x ⊙ₗ m₀))).hom =
        (𝟙_ C) ⊴ₗ u x ≫ μ (𝟙_ C) (x ⊙ₗ m₀) ≫ W.map (λₗ (x ⊙ₗ m₀)).hom := fun x => by
      rw [← actionUnitIso_hom_naturality, reassoc_of% (hμ (𝟙_ C) x), ← W.map_comp,
        ← leftUnitor_actionHom, ← naturality, leftUnitor_actionHom_assoc, Iso.inv_hom_id_assoc]
    exact ext (𝟙_ C) W hw _ _ n₁ n₂ n₃ m
  let l : W.LaxLeftLinear C := ⟨μ, left, fun c _ _ f => hn c f, assoc, unit⟩
  refine ⟨ModuleLineator.strong W, (λₗ m₀).inv ≫ u (𝟙_ C) ≫ W.map (λₗ m₀).hom,
    fun c => Eq.symm ?_⟩
  change c ⊴ₗ _ ≫ μ c m₀ = u c
  rw [actionHomRight_comp_assoc, actionHomRight_comp_assoc, hn, reassoc_of% (hμ c (𝟙_ C)),
    ← W.map_comp, ← rightUnitor_actionHom, ← naturality, rightUnitor_actionHom_assoc,
    Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc, Iso.inv_hom_id, actionHomRight_id,
    Category.id_comp]


end CatLib.IsRightExactProbe
