/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:00:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionRelativeCenter
public import CatLib.CategoryTheory.Abelian.DeligneMultilinear

/-! # Extending lineators from exterior products

For an action of a Deligne product, lineators of right exact linear functors
can be specified on pure pairs. The naturality and associativity diagrams
then hold on all objects by the universal property for transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false

universe v u
variable {E : Type*} [Category* E] [MonoidalCategory E]
    {M : Type u} [Category.{v} M] [MonoidalLeftAction E M] {F : M ⥤ M}

/-- An invertible, associative lineator determines a module functor.
The unit law follows from associativity applied at the tensor unit. -/
def ModuleFunctor.ofLineator (a : ∀ X : E, ∀ m : M, X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m))
    (left : ∀ {X Y : E} (f : X ⟶ Y) (m : M),
      f ⊵ₗ F.obj m ≫ (a Y m).hom = (a X m).hom ≫ F.map (f ⊵ₗ m))
    (right : ∀ (X : E) {m n : M} (g : m ⟶ n),
      X ⊴ₗ F.map g ≫ (a X n).hom = (a X m).hom ≫ F.map (X ⊴ₗ g))
    (assoc : ∀ (X Y : E) (m : M),
      (a (X ⊗ Y) m).hom ≫ F.map (αₗ X Y m).hom =
        (αₗ X Y (F.obj m)).hom ≫ X ⊴ₗ (a Y m).hom ≫ (a X (Y ⊙ₗ m)).hom) :
    ModuleFunctor E M M :=
  let b : RelativeHalfBraiding (curriedActionMop E M) (mop F) := {
    β X := (NatIso.ofComponents (a X) (fun f => right X f)).symm.mop
    naturality := fun {X Y} f => by
      apply Quiver.Hom.unmop_inj
      ext m
      change F.map (f ⊵ₗ m) ≫ (a Y m).inv = (a X m).inv ≫ f ⊵ₗ F.obj m
      simpa using (a X m).inv ≫= (left f m).symm =≫ (a Y m).inv
    monoidal X Y := by
      apply Quiver.Hom.unmop_inj
      ext m
      change F.map (αₗ X Y m).inv ≫ (a (X ⊗ Y) m).inv =
        𝟙 _ ≫ (a X _).inv ≫ 𝟙 _ ≫ X ⊴ₗ (a Y m).inv ≫ 𝟙 _ ≫ (αₗ X Y _).inv
      apply (cancel_mono (a (X ⊗ Y) m).hom).mp
      apply (cancel_mono (F.map (αₗ X Y m).hom)).mp
      simp only [Category.id_comp, Category.assoc, assoc, Iso.inv_hom_id_assoc,
        ← actionHomRight_comp_assoc, Iso.inv_hom_id, actionHomRight_id, Category.comp_id,
        ← F.map_comp, F.map_id] }
  b.moduleFunctor

variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Linear k C] [Abelian D] [Linear k D] [Abelian E] [Linear k E]
    [MonoidalCategory C] [MonoidalCategory D]
    (T : DeligneTensorProduct.{v,u} k C D E) [T.tensor.obj.Monoidal]
local notation "J" => T.tensor.obj

/-- The lineator diagrams restricted to the exterior products. -/
structure ExteriorLineator (F : M ⥤ M) where
  iso (P : C × D) (m : M) : (J).obj P ⊙ₗ F.obj m ≅ F.obj ((J).obj P ⊙ₗ m)
  left {P Q : C × D} (f : P ⟶ Q) (m : M) :
    (J).map f ⊵ₗ F.obj m ≫ (iso Q m).hom = (iso P m).hom ≫ F.map ((J).map f ⊵ₗ m)
  right (P : C × D) {m n : M} (g : m ⟶ n) :
    (J).obj P ⊴ₗ F.map g ≫ (iso P n).hom = (iso P m).hom ≫ F.map ((J).obj P ⊴ₗ g)
  assoc (P Q : C × D) (m : M) :
    (μIso (J) P Q).hom ⊵ₗ F.obj m ≫ (iso (P ⊗ Q) m).hom =
      (αₗ ((J).obj P) ((J).obj Q) (F.obj m)).hom ≫ (J).obj P ⊴ₗ (iso Q m).hom ≫
        (iso P ((J).obj Q ⊙ₗ m)).hom ≫ F.map (αₗ ((J).obj P) ((J).obj Q) m).inv ≫
          F.map ((μIso (J) P Q).hom ⊵ₗ m)

variable [Abelian M] [Linear k M] [LinearModuleCategory E M k]

namespace ExteriorLineator
variable {T} (b : ExteriorLineator T F) (h : rightExactLinear k M M F)

theorem rex (E : Type*) [Category* E] [MonoidalCategory E] [Abelian E]
    [Linear k E] [MonoidalLeftAction E M] [LinearModuleCategory E M k] (m : M) :
    rightExactLinear k E M (actionRight E m) :=
  ⟨inferInstanceAs (PreservesFiniteColimits (actionRight E m)), inferInstance⟩

/-- Extend the isomorphism for a fixed module object by full faithfulness
of restriction to exterior products. -/
def extend (m : M) : actionRight E (F.obj m) ≅ actionRight E m ⋙ F :=
  let a : (J) ⋙ actionRight E (F.obj m) ≅ (J) ⋙ actionRight E m ⋙ F :=
    NatIso.ofComponents (fun P => b.iso P m) (fun f => b.left f m)
  let l := rex (k := k) E (F.obj m)
  let r := rightExactLinear_comp k M (rex E m) h
  { hom := T.extendHom l r a.hom
    inv := T.extendHom r l a.inv
    hom_inv_id := T.hom_ext l l (fun P => by simp)
    inv_hom_id := T.hom_ext r r (fun P => by simp) }

/-- The extended lineator, evaluated at the acting object. -/
def lineator (X : E) (m : M) : X ⊙ₗ F.obj m ≅ F.obj (X ⊙ₗ m) := (b.extend h m).app X

@[simp] theorem lineator_pure (P : C × D) (m : M) :
    (b.lineator h ((J).obj P) m).hom = (b.iso P m).hom := by
  simp [lineator, extend]

@[reassoc] theorem lineator_left {X Y : E} (f : X ⟶ Y) (m : M) :
    f ⊵ₗ F.obj m ≫ (b.lineator h Y m).hom = (b.lineator h X m).hom ≫ F.map (f ⊵ₗ m) :=
  (b.extend h m).hom.naturality f

@[reassoc] theorem lineator_right (X : E) {m n : M} (g : m ⟶ n) :
    X ⊴ₗ F.map g ≫ (b.lineator h X n).hom =
      (b.lineator h X m).hom ≫ F.map (X ⊴ₗ g) := by
  let a : actionRight E (F.obj m) ⟶ actionRight E (F.obj n) :=
    { app X := X ⊴ₗ F.map g
      naturality _ _ f := (action_exchange f (F.map g)).symm }
  let c : actionRight E m ⟶ actionRight E n :=
    { app X := X ⊴ₗ g
      naturality _ _ f := (action_exchange f g).symm }
  have eq : a ≫ (b.extend h n).hom = (b.extend h m).hom ≫ Functor.whiskerRight c F := by
    apply T.hom_ext (rex E _) (rightExactLinear_comp k M (rex E _) h)
    intro P
    change (J).obj P ⊴ₗ F.map g ≫ (b.lineator h ((J).obj P) n).hom =
      (b.lineator h ((J).obj P) m).hom ≫ F.map ((J).obj P ⊴ₗ g)
    rw [lineator_pure, lineator_pure, b.right]
  exact NatTrans.congr_app eq X

/-- The lineator obtained by passing through two successive actions. -/
def iterated (X Y : E) (m : M) : (X ⊗ Y) ⊙ₗ F.obj m ⟶ F.obj ((X ⊗ Y) ⊙ₗ m) :=
  (αₗ X Y (F.obj m)).hom ≫ X ⊴ₗ (b.lineator h Y m).hom ≫
    (b.lineator h X (Y ⊙ₗ m)).hom ≫ F.map (αₗ X Y m).inv

theorem iterated_first {X X' : E} (f : X ⟶ X') (Y : E) (m : M) :
    (f ▷ Y) ⊵ₗ F.obj m ≫ b.iterated h X' Y m =
      b.iterated h X Y m ≫ F.map ((f ▷ Y) ⊵ₗ m) := by
  simp only [iterated, whiskerRight_actionHomLeft, Category.assoc,
    Iso.inv_hom_id_assoc, F.map_comp, ← action_exchange_assoc, lineator_left_assoc]
  simp

theorem iterated_second (X : E) {Y Y' : E} (g : Y ⟶ Y') (m : M) :
    (X ◁ g) ⊵ₗ F.obj m ≫ b.iterated h X Y' m =
      b.iterated h X Y m ≫ F.map ((X ◁ g) ⊵ₗ m) := by
  simp only [iterated, whiskerLeft_actionHomLeft, Category.assoc,
    Iso.inv_hom_id_assoc, F.map_comp]
  rw [← actionHomRight_comp_assoc, lineator_left, actionHomRight_comp,
    Category.assoc, lineator_right_assoc]
  simp

theorem pure_assoc (P Q : C × D) (m : M) :
    (b.lineator h ((J).obj P ⊗ (J).obj Q) m).hom =
      b.iterated h ((J).obj P) ((J).obj Q) m := by
  have eq := b.lineator_left h (μIso (J) P Q).hom m
  rw [lineator_pure, b.assoc] at eq
  simp only [iterated, lineator_pure]
  exact (cancel_mono (F.map ((actionRight E m).map (μIso (J) P Q).hom))).mp
    (by simp only [Category.assoc]; exact eq.symm)

private theorem extAlong (R : E ⥤ E) (r : rightExactLinear k E E R) (m : M)
    (a : ∀ X : E, R.obj X ⊙ₗ F.obj m ⟶ F.obj (R.obj X ⊙ₗ m))
    (nat : ∀ {X Y : E} (f : X ⟶ Y), R.map f ⊵ₗ F.obj m ≫ a Y =
      a X ≫ F.map (R.map f ⊵ₗ m))
    (eq : ∀ P : C × D, (b.lineator h (R.obj ((J).obj P)) m).hom = a ((J).obj P))
    (X : E) : (b.lineator h (R.obj X) m).hom = a X := by
  let s : R ⋙ actionRight E (F.obj m) ⟶ R ⋙ actionRight E m ⋙ F :=
    { app := a
      naturality _ _ f := nat f }
  have e : Functor.whiskerLeft R (b.extend h m).hom = s :=
    T.hom_ext (rightExactLinear_comp k M r (rex E _))
      (rightExactLinear_comp k M r (rightExactLinear_comp k M (rex E _) h)) eq
  exact NatTrans.congr_app e X

variable [RigidCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

theorem lineator_assoc (X Y : E) (m : M) :
    (b.lineator h (X ⊗ Y) m).hom ≫ F.map (αₗ X Y m).hom =
      (αₗ X Y (F.obj m)).hom ≫ X ⊴ₗ (b.lineator h Y m).hom ≫
        (b.lineator h X (Y ⊙ₗ m)).hom := by
  have e : (b.lineator h (X ⊗ Y) m).hom = b.iterated h X Y m := by
    let := (tensorRightAdjunction Y Yᘁ).isLeftAdjoint
    refine b.extAlong h (tensorRight Y)
      ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight Y)), inferInstance⟩
      m (fun W => b.iterated h W Y m) (fun f => b.iterated_first h f Y m) ?_ X
    intro P
    let Z := (J).obj P
    let := (tensorLeftAdjunction (ᘁZ) Z).isLeftAdjoint
    exact b.extAlong h (tensorLeft Z)
      ⟨inferInstanceAs (PreservesFiniteColimits (tensorLeft Z)), inferInstance⟩
      m (fun W => b.iterated h Z W m) (fun f => b.iterated_second h Z f m)
      (fun Q => b.pure_assoc h P Q m) Y
  rw [e]
  simp [iterated]

/-- The module structure on the original endofunctor, recovered using the
Deligne universal property in the acting variable. -/
def moduleFunctor : ModuleFunctor E M M :=
  ModuleFunctor.ofLineator (b.lineator h) (b.lineator_left h) (b.lineator_right h)
    (b.lineator_assoc h)

theorem μ_pure (P : C × D) (m : M) :
    μₗ (b.moduleFunctor h).toFunctor ((J).obj P) m = (b.iso P m).hom :=
  b.lineator_pure h P m

end ExteriorLineator

omit [MonoidalCategory C] [MonoidalCategory D] [T.tensor.obj.Monoidal] in
/-- The equation defining a module transformation can also be checked on
exterior products. -/
theorem DeligneTensorProduct.isModuleNatTrans_of_pure
    {P Q : RightExactModuleFunctor E M M k} (a : P.obj.toFunctor ⟶ Q.obj.toFunctor)
    (eq : ∀ (Z : C × D) (m : M),
      μₗ P.obj.toFunctor ((J).obj Z) m ≫ a.app ((J).obj Z ⊙ₗ m) =
        (J).obj Z ⊴ₗ a.app m ≫ μₗ Q.obj.toFunctor ((J).obj Z) m) :
    IsModuleNatTrans E a := by
  intro X m
  let l : actionRight E (P.obj.toFunctor.obj m) ⟶ actionRight E m ⋙ Q.obj.toFunctor :=
    { app Y := μₗ P.obj.toFunctor Y m ≫ a.app (Y ⊙ₗ m)
      naturality _ _ f := by
        change f ⊵ₗ _ ≫ _ = _ ≫ Q.obj.toFunctor.map (f ⊵ₗ _)
        rw [μₗ_naturality_left_assoc, a.naturality, Category.assoc] }
  let r : actionRight E (P.obj.toFunctor.obj m) ⟶ actionRight E m ⋙ Q.obj.toFunctor :=
    { app Y := Y ⊴ₗ a.app m ≫ μₗ Q.obj.toFunctor Y m
      naturality _ _ f := by
        change f ⊵ₗ _ ≫ _ = _ ≫ Q.obj.toFunctor.map (f ⊵ₗ _)
        rw [← action_exchange_assoc, μₗ_naturality_left, Category.assoc] }
  have e : l = r := T.hom_ext (ExteriorLineator.rex E _)
    (rightExactLinear_comp k M (ExteriorLineator.rex E _) Q.property) (fun Z => eq Z m)
  exact NatTrans.congr_app e X

end CatLib
