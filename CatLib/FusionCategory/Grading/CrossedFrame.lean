/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:44:37 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RegularComponent
public import CatLib.TensorCategory.Module.RegularTranslation

/-! # Crossed product coordinates for a strong grading

Galindo, *Crossed product tensor categories*, §3. We retain the
associators of the original category throughout.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 1200000
local notation "D" => γ.Component 1

theorem leftTranslation_equivalence {g : G} (X : γ.Component g) (h : IsTensorInvertible X.obj) :
    (MonoidalRightAction.actionLeft (D) X).IsEquivalence := by
  let := h.isEquivalence_tensorLeft
  refine { full := ⟨?_⟩, faithful := ⟨?_⟩, essSurj := ⟨?_⟩ }
  · intro m p f f' eq
    exact (γ.component k C 1).hom_ext ((tensorLeft X.obj).map_injective
      (show (tensorLeft X.obj).map f.hom = (tensorLeft X.obj).map f'.hom from
        congrArg (γ.component k C g).ι.map eq))
  · intro m p f
    let a := (tensorLeft X.obj).preimage (X := m.obj) (Y := p.obj) f.hom
    exact ⟨(γ.component k C 1).homMk a,
      (γ.component k C g).hom_ext ((tensorLeft X.obj).map_preimage f.hom)⟩
  · intro Z
    obtain ⟨V,⟨e⟩⟩ := γ.factor_of_invertible (h := 1) X.property h
      (Z := Z.obj) (by rw [mul_one]; exact Z.property)
    exact ⟨V,⟨(γ.component k C g).isoMk e.symm⟩⟩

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
  let := γ.leftTranslation_equivalence _ (γ.unit_image_invertible (P.chart g))
  exact (P.chart g).regularTwist_isEquivalence

/-- The natural commutation isomorphism defining the outer action. -/
def move (g : G) (V : D) : ((P.twist g).obj V).obj ⊗ P.X g ≅ P.X g ⊗ V.obj :=
  (γ.component k C g).ι.mapIso ((P.chart g).regularTwistIso.app V) ≪≫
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

/-- The factor set takes values in the neutral component. -/
def factor (g h : G) : D :=
  ⟨(P.X g ⊗ P.X h) ⊗ (P.X (g*h))ᘁ,
    γ.neutral_tensor_rightDual ⟨_,γ.tensor_support (P.line g).property (P.line h).property⟩
      (P.line (g*h))⟩

theorem factor_invertible (g h : G) : IsTensorInvertible (P.factor g h) := by
  let U := P.factor g h
  have a : IsTensorInvertible U.obj :=
    ((P.inv g).tensor (P.inv h)).tensor ((P.inv (g*h)).dual _)
  let V : D := ⟨U.objᘁ, by simpa using γ.rightDual_support U.property⟩
  let := (a.pairing_isIso (U.objᘁ : C)).2
  exact FiniteTensorCategory.invertible_of_rightInverse k (Y := V)
    ((γ.component k C 1).isoMk (asIso (η_ U.obj (U.objᘁ : C))).symm)

def factorIso (g h : G) : (P.factor g h).obj ⊗ P.X (g*h) ≅ P.X g ⊗ P.X h := by
  let Z := P.X (g*h)
  let := ((P.inv (g*h)).pairing_isIso (Zᘁ : C)).1
  exact (α_ _ (Zᘁ : C) Z) ≪≫
    (Iso.refl _ ⊗ᵢ asIso (ε_ Z (Zᘁ : C))) ≪≫ ρ_ _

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
end CatLib.FusionGrading
