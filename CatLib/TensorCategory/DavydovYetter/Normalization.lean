/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:04:38 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.CycleAssociativity
public import CatLib.CategoryTheory.Homological.Bar.Peel
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Normalized Davydov–Yetter cocycles

Use the standard normalization of the comonad resolution. It
requires vanishing on insertion of the comultiplication in every
position.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B E : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)

/-- A cocycle which annihilates all degeneracies under comparison. -/
def Normalized (f : cycles k p A E n) : Prop :=
  CatLib.Bar.Normalized (G) n (X := A) ((cyclesEquiv k p A E n).symm f).val

theorem normalized_comparison (f : (R A).cocycles k E n) :
    Normalized k p A E n (cyclesEquiv k p A E n f) ↔
      CatLib.Bar.Normalized (G) n (X := A) f.val := by
  rw [Normalized, LinearEquiv.symm_apply_apply]

theorem normalized_one (g : cycles k p A E 1) : Normalized k p A E 1 g := by
  let : Epi ((G).ε.app ((G).obj A)) := (L ((G).obj A)).epi
  let f := (cyclesEquiv k p A E 1).symm g
  exact CatLib.Bar.normalized_one (G) (X := A) f.val f.property

theorem normalized_product (g : cycles k p A B m) (f : cycles k p B E n)
    (hg : Normalized k p A B m g) (hf : Normalized k p B E n f) :
    Normalized k p A E (m+n) (productCycle k p A B E m n g f) := by
  let := comonad_additive p
  rw [productCycle, normalized_comparison]
  exact CatLib.Bar.Normalized.product hg hf

theorem OneProduct.normalized (f : cycles k p A E n) (h : OneProduct k p A n E f) :
    Normalized k p A E n f := by
  induction n generalizing E with
  | zero => exact False.elim h
  | succ n ih =>
    cases n with
    | zero => exact normalized_one k p A E f
    | succ n =>
      obtain ⟨B, g, t, hg, rfl⟩ := h
      exact normalized_product k p A B E (n+1) 1 g t (ih B g hg) (normalized_one k p B E t)

/-- Every class has a representative vanishing on all degeneracies. -/
theorem normalized_representative (x : H A E n) :
    ∃ f : cycles k p A E n, Normalized k p A E n f ∧ classOf k p A E n f = x := by
  cases n with
  | zero =>
    obtain ⟨f, rfl⟩ := classOf_surjective k p A E 0 x
    exact ⟨f, True.intro, rfl⟩
  | succ n =>
    obtain ⟨f, hf, rfl⟩ := oneProduct_representative k p A E (n+1) (by omega) x
    exact ⟨f, OneProduct.normalized k p A E (n+1) f hf, rfl⟩

end CatLib.DavydovYetter.Bar
