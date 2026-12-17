/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:50:52 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Meridian
public import CatLib.FusionCategory.Frobenius.ContractionSlots

/-! # Tensor bundles of test columns and dual rows

The labels of a bundle record a complete assignment of indices.
Structural changes preserve the test maps, including the unit maps
on empty bundles.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Type}

/-- A boundary remembers where each strand, tensor product and dual
came from, even when their evaluations are equal in the category. -/
inductive Shape (C : Type*) where
  | one
  | strand (X : C)
  | prod (A B : Shape C)
  | dual (A : Shape C)

variable [RightRigidCategory C]

@[reducible] def Shape.eval : Shape C → C
  | .one => 𝟙_ C
  | .strand X => X
  | .prod A B => A.eval ⊗ B.eval
  | .dual A => (A.eval)ᘁ

structure Bundle (C : Type*) [Category* C] [MonoidalCategory C] [RightRigidCategory C] (T : Type) where
  tag : Shape C
  col : T → (𝟙_ C ⟶ tag.eval)
  row : T → (tag.eval ⟶ 𝟙_ C)

namespace Bundle

abbrev obj (a : Bundle C T) := a.tag.eval

def empty : Bundle C T := ⟨.one,fun _ => 𝟙 _,fun _ => 𝟙 _⟩

def prod (a b : Bundle C T) : Bundle C T where
  tag := a.tag.prod b.tag
  col x := (λ_ (𝟙_ C)).inv ≫ (a.col x ⊗ₘ b.col x)
  row x := (a.row x ⊗ₘ b.row x) ≫ (λ_ (𝟙_ C)).hom

variable [BraidedCategory C]

inductive Reorder : (X Y : Shape C) → (X.eval ≅ Y.eval) → Prop where
  | refl (X) : Reorder X X (Iso.refl _)
  | symm {X Y e} : Reorder X Y e → Reorder Y X e.symm
  | trans {X Y Z e f} : Reorder X Y e → Reorder Y Z f → Reorder X Z (e ≪≫ f)
  | tensor {X Y Z W e f} : Reorder X Y e → Reorder Z W f →
      Reorder (X.prod Z) (Y.prod W) (e ⊗ᵢ f)
  | assoc (X Y Z) : Reorder (.prod (.prod X Y) Z) (.prod X (.prod Y Z))
      (α_ X.eval Y.eval Z.eval)
  | left (X) : Reorder (.prod .one X) X (λ_ X.eval)
  | right (X) : Reorder (.prod X .one) X (ρ_ X.eval)
  | braid (X Y) : Reorder (.prod X Y) (.prod Y X) (β_ X.eval Y.eval)

def Same (a b : Bundle C T) : Prop :=
  ∃ e : a.obj ≅ b.obj, Reorder a.tag b.tag e ∧
    (∀ t, a.col t ≫ e.hom = b.col t) ∧ ∀ t, e.hom ≫ b.row t = a.row t

namespace Same
variable {a b c d : Bundle C T}

theorem refl (a : Bundle C T) : Same a a :=
  ⟨_,.refl _,by simp,by simp⟩

theorem symm (h : Same a b) : Same b a := by
  obtain ⟨e,he,hc,hr⟩ := h
  exact ⟨_,he.symm,fun t => by rw [← hc,Category.assoc,Iso.symm_hom,Iso.hom_inv_id,
    Category.comp_id],fun t => by rw [← hr,Iso.symm_hom,Iso.inv_hom_id_assoc]⟩

theorem trans (h : Same a b) (h' : Same b c) : Same a c := by
  obtain ⟨e,he,hc,hr⟩ := h
  obtain ⟨f,hf,hc',hr'⟩ := h'
  exact ⟨_,he.trans hf,fun t => by rw [Iso.trans_hom,← Category.assoc,hc,hc'],
    fun t => by rw [Iso.trans_hom,Category.assoc,hr',hr]⟩

theorem tensor (h : Same a b) (h' : Same c d) :
    Same (a.prod c) (b.prod d) := by
  obtain ⟨e,he,hc,hr⟩ := h
  obtain ⟨f,hf,hc',hr'⟩ := h'
  refine ⟨_,he.tensor hf,?_,?_⟩
  · intro t
    change (_ ≫ (a.col t ⊗ₘ c.col t)) ≫ (e.hom ⊗ₘ f.hom) = _
    rw [Category.assoc,tensorHom_comp_tensorHom,hc,hc']
    rfl
  · intro t
    change (e.hom ⊗ₘ f.hom) ≫ (b.row t ⊗ₘ d.row t) ≫ _ = _
    rw [tensorHom_comp_tensorHom_assoc,hr,hr']
    rfl

theorem left (a : Bundle C T) : Same (empty.prod a) a := by
  refine ⟨_,.left _,?_,?_⟩
  · intro t
    dsimp [empty,prod,Shape.eval]
    monoidal
  · intro t
    dsimp [empty,prod,Shape.eval]
    monoidal

theorem assoc (a b c : Bundle C T) : Same ((a.prod b).prod c) (a.prod (b.prod c)) := by
  refine ⟨_,.assoc _ _ _,?_,?_⟩
  · intro t
    dsimp [prod,Shape.eval]
    monoidal
  · intro t
    dsimp [prod,Shape.eval]
    monoidal

theorem swap (a b : Bundle C T) : Same (a.prod b) (b.prod a) := by
  refine ⟨_,.braid _ _,?_,?_⟩
  · intro t
    dsimp [prod,Shape.eval]
    rw [Category.assoc,braiding_naturality,braiding_tensorUnit_left]
    monoidal
  · intro t
    dsimp [prod,Shape.eval]
    rw [← braiding_naturality_assoc,braiding_tensorUnit_left]
    monoidal

end Same
end Bundle
end CatLib.Frobenius.Contraction
