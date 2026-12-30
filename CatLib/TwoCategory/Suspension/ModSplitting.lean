/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
public import CatLib.CategoryTheory.Semisimple.SeparableMonad
public import CatLib.TwoCategory.Suspension.ModDirectSums

@[expose] public section
attribute [local instance] CategoryTheory.MonoidalCategory.MonoidalLeftAction.monoidalOppositeLeftAction
open CatLib
/-!
# Separable monads on finite semisimple module categories split

Let `T` be a separable monad on a finite semisimple module category in the bicategory of module
categories. Since its unit and multiplication are module transformations, the category acts on
the algebras of `T`; these form a finite semisimple category, as for a monad on a category
without action, and the free and forgetful functors are module functors which split `T`.

* `CategoryTheory.SemisimpleModuleCat.separableMonadsSplit`: the result.
-/

universe v u w v₁ u₁

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Bicategory
open CategoryTheory.Semisimple
open scoped MonoidalRightAction

namespace CategoryTheory.SemisimpleModuleCat
set_option backward.isDefEq.respectTransparency false

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]

variable {M : SemisimpleModuleCat.{v, u} k A} (p : M ⟶ M) [MonObj p]

/-- Forgetting the action sends a module monad to the monad of its underlying functor. -/
abbrev underlyingMonad : Monad M.carrier where
  toFunctor := p.functor
  η := (monadUnit p).hom.hom
  μ := (monadMul p).hom.hom
  assoc X := (congr_app (congrArg RightModuleFunctor.natTrans (MonObj.mul_assoc p)) X).trans (Category.id_comp _)
  left_unit X := congr_app (congrArg RightModuleFunctor.natTrans (MonObj.mul_one p)) X
  right_unit X := congr_app (congrArg RightModuleFunctor.natTrans (MonObj.one_mul p)) X

open Functor.LaxRightLinear Functor.OplaxRightLinear Functor.RightLinear

/-- The unit commutes with the lineators. -/
theorem unit_app_act (m : M.carrier) (c : A) :
    (monadUnit p).hom.hom.app (m ⊙ᵣ c) ≫ δᵣ p.functor m c = (monadUnit p).hom.hom.app m ⊵ᵣ c := by
  have h : (monadUnit p).hom.hom.app m ⊵ᵣ c ≫ μᵣ p.functor m c =
      μᵣ (𝟭 M.carrier) m c ≫ (monadUnit p).hom.hom.app (m ⊙ᵣ c) := RightModuleFunctor.isRightLinear (monadUnit p) m c
  have h' : (monadUnit p).hom.hom.app m ⊵ᵣ c ≫ μᵣ p.functor m c =
      (monadUnit p).hom.hom.app (m ⊙ᵣ c) := h.trans (Category.id_comp _)
  rw [← h', Category.assoc, μᵣ_comp_δᵣ, Category.comp_id]

/-- The multiplication commutes with the lineators. -/
theorem mul_app_act (m : M.carrier) (c : A) :
    (monadMul p).hom.hom.app (m ⊙ᵣ c) ≫ δᵣ p.functor m c =
      p.functor.map (δᵣ p.functor m c) ≫ δᵣ p.functor (p.functor.obj m) c ≫
        (monadMul p).hom.hom.app m ⊵ᵣ c := by
  have h : (monadMul p).hom.hom.app m ⊵ᵣ c ≫ μᵣ p.functor m c =
      (μᵣ p.functor (p.functor.obj m) c ≫ p.functor.map (μᵣ p.functor m c)) ≫
        (monadMul p).hom.hom.app (m ⊙ᵣ c) := RightModuleFunctor.isRightLinear (monadMul p) m c
  rw [← cancel_mono (μᵣ p.functor m c)]
  simp only [Category.assoc, δᵣ_comp_μᵣ, Category.comp_id, h]
  rw [δᵣ_comp_μᵣ_assoc, ← p.functor.map_comp_assoc, δᵣ_comp_μᵣ, p.functor.map_id,
    Category.id_comp]

/-- The structure morphism of an algebra. -/
abbrev algMap (X : (underlyingMonad p).Algebra) : p.functor.obj X.A ⟶ X.A := X.a

/-- The unit law of an algebra. -/
theorem unit_algMap (X : (underlyingMonad p).Algebra) : (monadUnit p).hom.hom.app X.A ≫ algMap p X = 𝟙
    X.A := X.unit

/-- The associativity law of an algebra. -/
theorem mul_algMap (X : (underlyingMonad p).Algebra) :
    (monadMul p).hom.hom.app X.A ≫ algMap p X = p.functor.map (algMap p X) ≫ algMap p X := X.assoc

/-- A morphism of algebras commutes with the structure morphisms. -/
theorem map_algMap {X Y : (underlyingMonad p).Algebra} (f : X ⟶ Y) :
    p.functor.map f.f ≫ algMap p Y = algMap p X ≫ f.f := f.h

/-- An algebra acted on by an object. -/
@[simps]
def algAct (X : (underlyingMonad p).Algebra) (c : A) : (underlyingMonad p).Algebra where
  A := X.A ⊙ᵣ c
  a := δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c
  unit := by
    change (monadUnit p).hom.hom.app (X.A ⊙ᵣ c) ≫ δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c = 𝟙 _
    rw [reassoc_of% unit_app_act p X.A c, ← comp_actionHomLeft, unit_algMap]
    exact id_actionHomLeft _ _
  assoc := by
    change (monadMul p).hom.hom.app (X.A ⊙ᵣ c) ≫ δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c =
      p.functor.map (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ≫ δᵣ p.functor X.A c ≫
        algMap p X ⊵ᵣ c
    rw [reassoc_of% mul_app_act p X.A c, ← comp_actionHomLeft, p.functor.map_comp,
      Category.assoc, δᵣ_naturality_left_assoc, ← comp_actionHomLeft, mul_algMap]

/-- A morphism of algebras acted on by an object. -/
@[simps]
def algActLeft {X Y : (underlyingMonad p).Algebra} (f : X ⟶ Y) (c : A) : algAct p X c ⟶ algAct p Y
    c where
  f := f.f ⊵ᵣ c
  h := by
    change p.functor.map (f.f ⊵ᵣ c) ≫ δᵣ p.functor Y.A c ≫ algMap p Y ⊵ᵣ c =
      (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ≫ f.f ⊵ᵣ c
    rw [δᵣ_naturality_left_assoc, ← comp_actionHomLeft, Category.assoc, ← comp_actionHomLeft,
      map_algMap]

/-- An algebra acted on by a morphism. -/
@[simps]
def algActRight (X : (underlyingMonad p).Algebra) {c c' : A} (g : c ⟶ c') : algAct p X c ⟶ algAct p
    X c' where
  f := X.A ⊴ᵣ g
  h := by
    change p.functor.map (X.A ⊴ᵣ g) ≫ δᵣ p.functor X.A c' ≫ algMap p X ⊵ᵣ c' =
      (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ≫ X.A ⊴ᵣ g
    rw [δᵣ_naturality_right_assoc, action_exchange, Category.assoc]

/-- The action on the algebras. -/
@[reducible]
def algAction : MonoidalRightAction A (underlyingMonad p).Algebra where
  actionObj X c := algAct p X c
  actionHomLeft f c := algActLeft p f c
  actionHomRight X _ _ g := algActRight p X g
  actionHom {c c' X Y} f g := algActLeft p f c ≫ algActRight p Y g
  actionAssocIso X c c' := Monad.Algebra.isoMk (αᵣ X.A c c') (by
    change p.functor.map (αᵣ X.A c c').hom ≫
        δᵣ p.functor (X.A ⊙ᵣ c) c' ≫ (δᵣ p.functor X.A c ≫ algMap p X ⊵ᵣ c) ⊵ᵣ c' =
      (δᵣ p.functor X.A (c ⊗ c') ≫ algMap p X ⊵ᵣ (c ⊗ c')) ≫ (αᵣ X.A c c').hom
    simp only [comp_actionHomLeft, actionHomLeft_tensor, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    exact (δᵣ_associativity_assoc p.functor X.A c c' _).symm)
  actionUnitIso X := Monad.Algebra.isoMk (ρᵣ X.A) (by
    change p.functor.map (ρᵣ X.A).hom ≫ algMap p X =
      (δᵣ p.functor X.A (𝟙_ A) ≫ algMap p X ⊵ᵣ 𝟙_ A) ≫ (ρᵣ X.A).hom
    rw [Category.assoc, ← actionUnitIso_hom_naturality, ← Category.assoc]
    congr 1
    have h := δᵣ_unitality_inv (C := A) p.functor X.A
    rw [← cancel_epi (p.functor.map (ρᵣ X.A).inv), ← p.functor.map_comp, Iso.inv_hom_id,
      ← Category.assoc, ← h, p.functor.map_id, Iso.inv_hom_id])
  actionHom_def _ _ := rfl
  actionHomRight_id c X := Monad.Algebra.Hom.ext (MonoidalRightAction.actionHomRight_id c X.A)
  id_actionHomLeft c X := Monad.Algebra.Hom.ext (MonoidalRightAction.id_actionHomLeft c X.A)
  actionHom_comp f₁ f₂ g₁ g₂ := Monad.Algebra.Hom.ext (by
    change (f₁.f ≫ f₂.f) ⊵ᵣ _ ≫ _ ⊴ᵣ (g₁ ≫ g₂) =
      (f₁.f ⊵ᵣ _ ≫ _ ⊴ᵣ g₁) ≫ f₂.f ⊵ᵣ _ ≫ _ ⊴ᵣ g₂
    simp only [← MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_comp])
  actionAssocIso_hom_naturality f g h := Monad.Algebra.Hom.ext (by
    change (f.f ⊵ᵣ _ ≫ _ ⊴ᵣ (g ⊗ₘ h)) ≫ (αᵣ _ _ _).hom =
      (αᵣ _ _ _).hom ≫ (f.f ⊵ᵣ _ ≫ _ ⊴ᵣ g) ⊵ᵣ _ ≫ _ ⊴ᵣ h
    simp only [← MonoidalRightAction.actionHom_def,
      MonoidalRightAction.actionAssocIso_hom_naturality])
  actionUnitIso_hom_naturality f := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionUnitIso_hom_naturality f.f)
  actionHomRight_whiskerRight g c X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHomRight_whiskerRight g c X.A)
  whiskerRight_actionHomLeft c _ _ g X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.whiskerRight_actionHomLeft c g X.A)
  actionHom_associator c₁ c₂ c₃ X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHom_associator c₁ c₂ c₃ X.A)
  actionHom_leftUnitor c X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHom_leftUnitor c X.A)
  actionHom_rightUnitor c X := Monad.Algebra.Hom.ext
    (MonoidalRightAction.actionHom_rightUnitor c X.A)

attribute [local instance] algAction

/-- The free algebras commute with the actions. -/
@[reducible]
def freeRightLinear : (underlyingMonad p).free.RightLinear A :=
  let e : ∀ (m : M.carrier) (c : A), algAct p ((underlyingMonad p).free.obj m) c ≅ (underlyingMonad
      p).free.obj (m ⊙ᵣ c) :=
    fun m c => Monad.Algebra.isoMk (μᵣIso p.functor m c) (by
      change p.functor.map (μᵣ p.functor m c) ≫ (monadMul p).hom.hom.app (m ⊙ᵣ c) =
        (δᵣ p.functor (p.functor.obj m) c ≫ (monadMul p).hom.hom.app m ⊵ᵣ c) ≫ μᵣ p.functor m c
      rw [← cancel_mono (δᵣ p.functor m c)]
      simp only [Category.assoc, μᵣ_comp_δᵣ, Category.comp_id, mul_app_act p m c]
      rw [← p.functor.map_comp_assoc, μᵣ_comp_δᵣ, p.functor.map_id, Category.id_comp])
  { μᵣ := fun m c => (e m c).hom
    μᵣ_naturality_right := fun m _ _ g => Monad.Algebra.Hom.ext
      (μᵣ_naturality_right p.functor m g)
    μᵣ_naturality_left := fun f c => Monad.Algebra.Hom.ext (μᵣ_naturality_left p.functor f c)
    μᵣ_associativity := fun m c c' => Monad.Algebra.Hom.ext (μᵣ_associativity p.functor m c c')
    μᵣ_unitality := fun m => Monad.Algebra.Hom.ext (μᵣ_unitality (C := A) p.functor m)
    δᵣ := fun m c => (e m c).inv
    δᵣ_naturality_right := fun m _ _ g => Monad.Algebra.Hom.ext
      (δᵣ_naturality_right p.functor m g)
    δᵣ_naturality_left := fun f c => Monad.Algebra.Hom.ext (δᵣ_naturality_left p.functor f c)
    δᵣ_associativity := fun m c c' => Monad.Algebra.Hom.ext (δᵣ_associativity p.functor m c c')
    δᵣ_unitality_inv := fun m => Monad.Algebra.Hom.ext
      (δᵣ_unitality_inv (C := A) p.functor m)
    μᵣ_comp_δᵣ := fun m c => (e m c).hom_inv_id
    δᵣ_comp_μᵣ := fun m c => (e m c).inv_hom_id }

/-- The forgetful functor commutes with the actions, strictly. -/
@[reducible]
def forgetRightLinear : (underlyingMonad p).forget.RightLinear A where
  μᵣ X c := 𝟙 (X.A ⊙ᵣ c)
  μᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  μᵣ_associativity X c c' := by
    change 𝟙 _ ≫ (αᵣ X.A c c').hom = (αᵣ X.A c c').hom ≫ (𝟙 (X.A ⊙ᵣ c)) ⊵ᵣ c' ≫ 𝟙 _
    simp
  μᵣ_unitality _ := (Category.id_comp _).symm
  δᵣ X c := 𝟙 (X.A ⊙ᵣ c)
  δᵣ_naturality_right _ _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_naturality_left _ _ := (Category.comp_id _).trans (Category.id_comp _).symm
  δᵣ_associativity X c c' := by
    change 𝟙 _ ≫ (αᵣ X.A c c').hom = (αᵣ X.A c c').hom ≫ 𝟙 _ ≫ (𝟙 (X.A ⊙ᵣ c)) ⊵ᵣ c'
    simp
  δᵣ_unitality_inv _ := (Category.comp_id _).symm
  μᵣ_comp_δᵣ _ _ := Category.comp_id _
  δᵣ_comp_μᵣ _ _ := Category.comp_id _

attribute [local instance] freeRightLinear forgetRightLinear

/-- The underlying monad is additive. -/
theorem additive_monad : Functor.Additive (((underlyingMonad p) : Monad M.carrier) : M.carrier ⥤
    M.carrier) :=
  additive_functor p

/-- The underlying monad is linear. -/
theorem linear_monad : Functor.Linear k (((underlyingMonad p) : Monad M.carrier) : M.carrier ⥤
    M.carrier) :=
  linear_functor p

attribute [local instance] additive_monad linear_monad

section Separable

variable {p} (Δ : SeparabilitySection p)

/-- Forgetting the action preserves both linearity laws of a separability section. -/
def underlyingSeparation : MonadSeparation (underlyingMonad p) where
  sectionMap := (show p ⟶ p ≫ p from Δ.sec).hom.hom
  section_mul X := congr_app (congrArg RightModuleFunctor.natTrans Δ.sec_mul) X
  left_linear X := (congr_app (congrArg RightModuleFunctor.natTrans Δ.bimodule.2) X).trans
    (congrArg (_ ≫ ·) (Category.id_comp _))
  right_linear X := (congr_app (congrArg RightModuleFunctor.natTrans Δ.bimodule.1) X).trans
    (congrArg (_ ≫ ·) (Category.id_comp _))

/-- The section of the action commutes with the lineators. -/
theorem liftMap_act (X : (underlyingMonad p).Algebra) (a : A) :
    (underlyingSeparation Δ).liftMap X ⊵ᵣ a ≫ μᵣ p.functor X.A a =
      (underlyingSeparation Δ).liftMap (algAct p X a) := by
  let c : p ⟶ p ≫ p := Δ.sec
  change ((monadUnit p).hom.hom.app X.A ≫ c.hom.hom.app X.A ≫ p.functor.map (algMap p X)) ⊵ᵣ a ≫
    μᵣ p.functor X.A a = (monadUnit p).hom.hom.app (X.A ⊙ᵣ a) ≫ c.hom.hom.app (X.A ⊙ᵣ a) ≫
      p.functor.map (algMap p (algAct p X a))
  have hc : c.hom.hom.app X.A ⊵ᵣ a ≫ μᵣ p.functor (p.functor.obj X.A) a ≫
      p.functor.map (μᵣ p.functor X.A a) = μᵣ p.functor X.A a ≫ c.hom.hom.app (X.A ⊙ᵣ a) := RightModuleFunctor.isRightLinear c X.A a
  have hc' : c.hom.hom.app X.A ⊵ᵣ a ≫ μᵣ p.functor (p.functor.obj X.A) a =
      μᵣ p.functor X.A a ≫ c.hom.hom.app (X.A ⊙ᵣ a) ≫ p.functor.map (δᵣ p.functor X.A a) := by
    rw [← Category.assoc (μᵣ p.functor X.A a), ← hc, Category.assoc, Category.assoc,
      ← p.functor.map_comp, μᵣ_comp_δᵣ, p.functor.map_id, Category.comp_id]
  simp only [comp_actionHomLeft, Category.assoc]
  rw [μᵣ_naturality_left, reassoc_of% hc', ← p.functor.map_comp, ← unit_app_act p X.A a,
    Category.assoc, δᵣ_comp_μᵣ_assoc]
  rfl

/-- The action on the algebras is bilinear. -/
theorem isLinearRightAction_algebra : IsLinearRightAction k A (underlyingMonad p).Algebra where
  add_actionHomLeft f g a :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.add_actionHomLeft (k := k) f.f g.f a)
  smul_actionHomLeft r _ _ f a :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.smul_actionHomLeft r f.f a)
  actionHomRight_add X _ _ f g :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.actionHomRight_add (k := k) X.A f g)
  actionHomRight_smul r X _ _ f :=
    Monad.Algebra.Hom.ext (IsLinearRightAction.actionHomRight_smul r X.A f)

end Separable

variable (k A) in
/-- Separable monads split in the bicategory of finite semisimple module categories. -/
theorem separableMonadsSplit :
    SeparableMonadsSplit (SemisimpleModuleCat.{v, max u v} k A) := by
  intro M p _ hp
  let Δ := hp.section_
  let d := underlyingSeparation Δ
  have hsemi := d.isFiniteSemisimple (Linear.IsFiniteSemisimple.of_admits k M.carrier)
  let E : SemisimpleModuleCat.{v, max u v} k A :=
    { carrier := (underlyingMonad p).Algebra
      action := algAction p
      isFiniteAbelian := hsemi.admitsFiniteAbelian
      isSemisimple := hsemi.toHasSimpleBiproducts
      isLinearRightAction := isLinearRightAction_algebra }
  let l : M ⟶ E :=
    letI := freeRightLinear p
    ofLinear (underlyingMonad p).free
  let r : E ⟶ M :=
    letI := forgetRightLinear p
    ofLinear (underlyingMonad p).forget
  let unit : 𝟙 M ⟶ l ≫ r :=
    RightModuleFunctor.homMk
      { app := fun X => (monadUnit p).hom.hom.app X
        naturality := fun _ _ f => (monadUnit p).hom.hom.naturality f } fun m a => by
      change (monadUnit p).hom.hom.app m ⊵ᵣ a ≫ 𝟙 _ ≫ μᵣ p.functor m a =
        𝟙 _ ≫ (monadUnit p).hom.hom.app (m ⊙ᵣ a)
      rw [Category.id_comp, ← unit_app_act p m a, Category.assoc, δᵣ_comp_μᵣ]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  let counit : r ≫ l ⟶ 𝟙 E :=
    RightModuleFunctor.homMk
      { app := fun X => ⟨X.a, X.assoc.symm⟩
        naturality := fun _ _ f => Monad.Algebra.Hom.ext f.h } fun X a => Monad.Algebra.Hom.ext (by
      change algMap p X ⊵ᵣ a ≫ 𝟙 _ =
        (μᵣ p.functor X.A a ≫ p.functor.map (𝟙 _)) ≫ δᵣ p.functor X.A a ≫ algMap p X ⊵ᵣ a
      simp)
  let adj : Bicategory.Adjunction l r :=
    { unit := unit
      counit := counit
      left_triangle := by
        rw [Bicategory.leftZigzag_eq]
        refine hom₂_ext fun X => Monad.Algebra.Hom.ext ?_
        change p.functor.map ((monadUnit p).hom.hom.app X) ≫ 𝟙 _ ≫ (monadMul p).hom.hom.app X = 𝟙 _ ≫ 𝟙 _
        exact ((congrArg (p.functor.map ((monadUnit p).hom.hom.app X) ≫ ·) (Category.id_comp _)).trans
          ((underlyingMonad p).right_unit X)).trans
            (Category.id_comp _).symm
      right_triangle := by
        rw [Bicategory.rightZigzag_eq]
        refine hom₂_ext fun X => ?_
        change (monadUnit p).hom.hom.app X.A ≫ 𝟙 _ ≫ algMap p X = 𝟙 _ ≫ 𝟙 _
        exact (congrArg ((monadUnit p).hom.hom.app X.A ≫ ·) (Category.id_comp _)).trans
          ((unit_algMap p X).trans (Category.id_comp _).symm) }
  let S : MonadSplitting p l r :=
    { adj := adj
      ψ := RightModuleFunctor.isoMk (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) fun m a => by
          change 𝟙 _ ⊵ᵣ a ≫ μᵣ p.functor m a = (𝟙 _ ≫ μᵣ p.functor m a) ≫ 𝟙 _
          simp
      mul := by
        simp only [Bicategory.Adjunction.monadMulHom, Category.assoc]
        refine hom₂_ext fun X => ?_
        change 𝟙 _ ≫ 𝟙 _ ≫ (monadMul p).hom.hom.app X ≫ 𝟙 _ ≫ 𝟙 _ =
          p.functor.map (𝟙 _) ≫ 𝟙 _ ≫ (monadMul p).hom.hom.app X
        rw [p.functor.map_id]
        exact congrArg (fun t => 𝟙 _ ≫ 𝟙 _ ≫ t)
          ((congrArg ((monadMul p).hom.hom.app X ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)) }
  let s : 𝟙 E ⟶ r ≫ l :=
    RightModuleFunctor.homMk d.counitSection fun X a => Monad.Algebra.Hom.ext (by
        change d.liftMap X ⊵ᵣ a ≫ μᵣ p.functor X.A a ≫ p.functor.map (𝟙 _) =
          𝟙 _ ≫ d.liftMap (algAct p X a)
        rw [p.functor.map_id, Category.comp_id, Category.id_comp]
        exact liftMap_act Δ X a)
  exact ⟨⟨E, l, r, S, ⟨s, hom₂_ext fun X => (d.freeRetract X).retract⟩⟩⟩

end CategoryTheory.SemisimpleModuleCat
