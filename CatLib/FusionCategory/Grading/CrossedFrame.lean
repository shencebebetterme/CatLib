/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:44:37 +08:00
-/
module

public import CatLib.TensorCategory.Grading.Crossed.Components
public import CatLib.CategoryTheory.Monoidal.Duality.BiproductDuality
public import CatLib.TensorCategory.Module.RegularTranslation

/-! # Crossed product coordinates for a strong grading

Galindo, *Crossed product tensor categories*, §3. We retain the
associators of the original category throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinearGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type*} [Group G] (γ : LinearGrading k C G)
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1

theorem leftTranslation_equivalence {g : G} (X : γ.Component g) (h : IsTensorInvertible X.obj) :
    (MonoidalRightAction.actionLeft (D) X).IsEquivalence := by
  let := h.isEquivalence_tensorLeft
  refine { full := ⟨?_⟩, faithful := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro m p f f' eq
    exact (γ.component 1).hom_ext ((tensorLeft X.obj).map_injective
      (show (tensorLeft X.obj).map f.hom = (tensorLeft X.obj).map f'.hom from
        congrArg (γ.component g).ι.map eq))
  · intro m p f
    let a := (tensorLeft X.obj).preimage (X := m.obj) (Y := p.obj) f.hom
    exact ⟨(γ.component 1).homMk a,
      (γ.component g).hom_ext ((tensorLeft X.obj).map_preimage f.hom)⟩
  · intro Z
    obtain ⟨V,⟨e⟩⟩ := γ.factor_of_invertible (h := 1) X.property h
      (Z := Z.obj) (by rw [mul_one]; exact Z.property)
    exact ⟨V,⟨(γ.component g).isoMk e.symm⟩⟩

structure Frame where
  line : ∀ g : G, γ.Component g
  inv : ∀ g, IsTensorInvertible (line g).obj

variable {γ}

def IsStrong.frame (s : γ.IsStrong) : γ.Frame where
  line g := ⟨_, (s.invertible g).choose_spec.1⟩
  inv g := (s.invertible g).choose_spec.2

namespace Frame
variable (P : γ.Frame)

abbrev X (g : G) := (P.line g).obj

def chart (g : G) := γ.regularComponent (P.line g) (P.inv g)

/-- Translation through the chosen invertible, as a strong monoidal functor. -/
abbrev twist (g : G) := (P.chart g).regularTwist

instance (g : G) : (P.twist g).IsEquivalence := by
  let := γ.leftTranslation_equivalence ((P.chart g).toFunctor.obj (𝟙_ (D)))
    ((P.inv g).of_iso (λ_ (P.X g)).symm)
  exact (P.chart g).regularTwist_isEquivalence

/-- The natural commutation isomorphism defining the outer action. -/
def move (g : G) (V : D) : ((P.twist g).obj V).obj ⊗ P.X g ≅ P.X g ⊗ V.obj :=
  (γ.component g).ι.mapIso ((P.chart g).regularTwistIso.app V) ≪≫
    whiskerRightIso (λ_ (P.X g)) V.obj

@[reassoc] theorem move_natural (g : G) {V W : D} (f : V ⟶ W) :
    ((P.twist g).map f).hom ▷ P.X g ≫ (P.move g W).hom =
      (P.move g V).hom ≫ P.X g ◁ f.hom := by
  have e : ((P.twist g).map f).hom ▷ P.X g ≫ ((P.chart g).regularTwistIso.hom.app W).hom =
      ((P.chart g).regularTwistIso.hom.app V).hom ≫ (𝟙_ C ⊗ P.X g) ◁ f.hom :=
    congrArg InducedCategory.Hom.hom ((P.chart g).regularTwistIso.hom.naturality f)
  change _ ≫ ((P.chart g).regularTwistIso.hom.app W).hom ≫ (λ_ (P.X g)).hom ▷ W.obj =
    (((P.chart g).regularTwistIso.hom.app V).hom ≫ (λ_ (P.X g)).hom ▷ V.obj) ≫ _
  rw [← Category.assoc, e, Category.assoc, Category.assoc, whisker_exchange]

/-- Only the chosen lines need inverses. -/
def back (g : G) : C := (P.inv g).choose

@[instance_reducible] def linePairing (g : G) : ExactPairing (P.X g) (P.back g) :=
  exactPairingOfTensorInverse (P.inv g).choose_spec.1.some.symm (P.inv g).choose_spec.2.some

def evalLine (g : G) : P.back g ⊗ P.X g ≅ 𝟙_ C := by
  let := P.linePairing g
  let := ((P.inv g).pairing_isIso (P.back g)).1
  exact asIso (ε_ (P.X g) (P.back g))

theorem back_inv (g : G) : IsTensorInvertible (P.back g) :=
  ⟨P.X g,(P.inv g).choose_spec.2,(P.inv g).choose_spec.1⟩

def coefficient (g : G) (Y : γ.Component g) : D :=
  ⟨Y.obj ⊗ P.back g,by
    have a := TensorGrading.inverse_grade (γ := γ.grading) (P.line g).property (P.inv g)
      (Y := P.back g) (P.inv g).choose_spec.1.some
    simpa only [mul_inv_cancel] using γ.tensor_support Y.property a⟩

def cancel (g : G) (Y : γ.Component g) : (P.coefficient g Y).obj ⊗ P.X g ≅ Y.obj :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (P.evalLine g) ≪≫ ρ_ _

/-- The factor set takes values in the neutral component. -/
def factor (g h : G) : D :=
  P.coefficient (g*h) ⟨_,γ.tensor_support (P.line g).property (P.line h).property⟩

theorem factor_invertible (g h : G) : IsTensorInvertible (P.factor g h) :=
  γ.neutral_invertible _ (((P.inv g).tensor (P.inv h)).tensor (P.back_inv (g*h)))

def factorIso (g h : G) : (P.factor g h).obj ⊗ P.X (g*h) ≅ P.X g ⊗ P.X h :=
  P.cancel (g*h) ⟨_,γ.tensor_support (P.line g).property (P.line h).property⟩

def product (g h : G) (V W : D) : D := (V ⊗ (P.twist g).obj W) ⊗ P.factor g h

/-- Multiplication in the coordinates [V,g] = V ⊗ X_g. -/
def tensorIso (g h : G) (V W : D) :
    (P.product g h V W).obj ⊗ P.X (g*h) ≅ (V.obj ⊗ P.X g) ⊗ (W.obj ⊗ P.X h) :=
  (α_ (V.obj ⊗ ((P.twist g).obj W).obj) (P.factor g h).obj (P.X (g*h))) ≪≫
  whiskerLeftIso _ (P.factorIso g h) ≪≫
  (α_ _ _ _).symm ≪≫ whiskerRightIso
    (α_ _ _ _ ≪≫ whiskerLeftIso _ (P.move g W) ≪≫ (α_ _ _ _).symm) _ ≪≫ α_ _ _ _

theorem tensorIso_natural (g h : G) {V V' W W' : D} (f : V ⟶ V') (u : W ⟶ W') :
    (((f.hom ⊗ₘ ((P.twist g).map u).hom) ▷ (P.factor g h).obj) ▷ P.X (g*h)) ≫
        (P.tensorIso g h V' W').hom =
      (P.tensorIso g h V W).hom ≫ ((f.hom ▷ P.X g) ⊗ₘ (u.hom ▷ P.X h)) := by
  let a := ((P.twist g).map u).hom
  have m : (a ⊗ₘ 𝟙 (P.X g)) ≫ (P.move g W').hom =
      (P.move g W).hom ≫ (𝟙 (P.X g) ⊗ₘ u.hom) := by
    rw [tensorHom_id, id_tensorHom]
    exact P.move_natural g u
  simp only [tensorIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
  simp only [← tensorHom_id, ← id_tensorHom]
  rw [← id_tensorHom_id (P.X g) (P.X h), associator_inv_naturality_assoc,
    ← associator_naturality (f.hom ⊗ₘ 𝟙 (P.X g)) u.hom (𝟙 (P.X h))]
  simp only [tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.assoc,
    associator_naturality_assoc]
  rw [← associator_inv_naturality f.hom (𝟙 (P.X g)) u.hom, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, m]

end Frame
end CatLib.LinearGrading
