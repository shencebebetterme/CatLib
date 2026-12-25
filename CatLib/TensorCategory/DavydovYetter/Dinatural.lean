/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:42:49 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Simultaneous
public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # GHS Lemma 3.13 on tuples of any length

A mate in the full word turns simultaneous naturality into dinaturality.
The two maps on each diagonal are the dual action of a tuple of arrows
and its ordinary action on the other tensor factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}

variable [RightRigidCategory D]

/-- The component types in GHS (3.32), including the empty tuple. -/
abbrev Diagonal (F : C ⥤ D) (n : ℕ) (P R Q : D) :=
  ∀ x : Word C n, (product F n R x)ᘁ ⊗ product F n P x ⟶ Q

/-- Dinaturality for an arbitrary tuple of morphisms. -/
def Dinatural (g : Diagonal F n P R Q) : Prop :=
  ∀ {x y : Word C n} (f : Maps n x y),
    (act F (𝟙 R) f)ᘁ ▷ product F n P x ≫ g x =
      (product F n R y)ᘁ ◁ act F (𝟙 P) f ≫ g y

/-- Bend the output word to the input side. -/
def bend (t : Family F n P R Q) : Diagonal F n P R Q := fun x =>
  (tensorLeftHomEquiv _ (product F n R x) _ _).symm (t x)

/-- Unbend the dual input word. -/
def unbend (g : Diagonal F n P R Q) : Family F n P R Q := fun x =>
  tensorLeftHomEquiv _ (product F n R x) _ _ (g x)

@[simp] theorem unbend_bend (t : Family F n P R Q) : unbend (bend t) = t :=
  funext fun _ => Equiv.apply_symm_apply _ _

@[simp] theorem bend_unbend (g : Diagonal F n P R Q) : bend (unbend g) = g :=
  funext fun _ => Equiv.symm_apply_apply _ _

theorem dinatural_iff (t : Family F n P R Q) : Dinatural (bend t) ↔ Natural t := by
  rw [natural_iff]
  unfold Dinatural bend
  simp only [HopfDouble.slide, ← tensorLeftHomEquiv_symm_naturality, Equiv.apply_eq_iff_eq]
  exact ⟨fun h _ _ f => (h f).symm, fun h _ _ f => (h f).symm⟩

/-- A dinatural family gives a genuine cowedge over the product category. -/
def cowedge (g : Diagonal F n P R Q) (h : Dinatural g) :
    Cowedge (HopfDouble.integrand (functor F n P) (functor F n R)) :=
  Cowedge.mk Q (fun x : Tuple C n => g x.letters) (fun _ _ f => h f)

variable (k : Type*) [CommRing k] [Preadditive D] [Linear k D]

/-- Dinatural cochains form a submodule under pointwise operations. -/
def dinat (F : C ⥤ D) (n : ℕ) (P R Q : D) : Submodule k (Diagonal F n P R Q) where
  carrier := { g | Dinatural g }
  zero_mem' := by intro _ _ _; simp
  add_mem' {g h} hg hh := by
    intro x y f
    rw [Pi.add_apply, Pi.add_apply, Preadditive.comp_add, Preadditive.comp_add, hg f, hh f]
  smul_mem' r g hg := by
    intro x y f
    rw [Pi.smul_apply, Pi.smul_apply, Linear.comp_smul, Linear.comp_smul, hg f]

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- The linear equivalence in GHS (3.31). -/
def bendEquiv (F : C ⥤ D) (n : ℕ) (P R Q : D) :
    cochains F n P R Q k ≃ₗ[k] dinat k F n P R Q where
  toFun t := ⟨bend t.val, (dinatural_iff _).mpr t.property⟩
  invFun g := ⟨unbend g.val, (dinatural_iff _).mp (by rw [bend_unbend]; exact g.property)⟩
  left_inv _ := Subtype.ext (unbend_bend _)
  right_inv _ := Subtype.ext (bend_unbend _)
  map_add' t s := by
    apply Subtype.ext
    funext x
    change bend (t.val + s.val) x = bend t.val x + bend s.val x
    simp [bend, tensorLeftHomEquiv, Preadditive.add_comp]
  map_smul' r t := by
    apply Subtype.ext
    funext x
    change bend (r • t.val) x = r • bend t.val x
    simp [bend, tensorLeftHomEquiv]

end Inputs
end CatLib.DavydovYetter.Bar
