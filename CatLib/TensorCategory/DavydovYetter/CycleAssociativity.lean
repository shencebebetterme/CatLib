/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:03:48 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Factorization
public import CatLib.CategoryTheory.Homological.Bar.ExtendAssociative
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The signed product is associative on cocycles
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

variable (T : RelativeCenter F) {i j : ℕ}

/-- Change only the natural-number index on a cocycle. -/
def regradeCycle (e : i = j) (f : cycles k p A E i) : cycles k p A E j := e ▸ f

theorem regradeCycle_eq (e : i = j) (f : (R A).cocycles k E i) (g : (R A).cocycles k E j)
    (h : f.val = CatLib.Bar.reindex (G) A e ≫ g.val) :
    regradeCycle k p A E e (cyclesEquiv k p A E i f) = cyclesEquiv k p A E j g := by
  subst j
  have h' : f = g := Subtype.ext (h.trans (id_comp _))
  subst g
  rfl

/-- The product with the sign of FGS Theorem 4.12 is associative
before quotienting out coboundaries. -/
theorem productCycle_assoc (g : cycles k p A B m) (f : cycles k p B E n)
    (t : cycles k p E T i) :
    regradeCycle k p A T (Nat.add_assoc m n i)
      (productCycle k p A E T (m+n) i (productCycle k p A B E m n g f) t) =
    productCycle k p A B T m (n+i) g (productCycle k p B E T n i f t) := by
  let := comonad_additive p
  obtain ⟨g, rfl⟩ := (cyclesEquiv k p A B m).surjective g
  obtain ⟨f, rfl⟩ := (cyclesEquiv k p B E n).surjective f
  obtain ⟨t, rfl⟩ := (cyclesEquiv k p E T i).surjective t
  simp only [productCycle, LinearEquiv.symm_apply_apply]
  apply regradeCycle_eq
  change CatLib.Bar.liftMap (G) (m+n)
    (CatLib.Bar.liftMap (G) m g.val n ≫ f.val) i ≫ t.val = _
  rw [CatLib.Bar.liftMap_comp, assoc, assoc]
  rfl

theorem oneProduct_regrade (e : i = j) (f : cycles k p A E i) (hf : OneProduct k p A i E f) :
    OneProduct k p A j E (regradeCycle k p A E e f) := by
  subst j
  exact hf

/-- A product of products of one-cocycles is also such a product. -/
theorem OneProduct.mul (g : cycles k p A B m) (f : cycles k p B E n)
    (hg : OneProduct k p A m B g) (hf : OneProduct k p B n E f) :
    OneProduct k p A (m+n) E (productCycle k p A B E m n g f) := by
  induction n generalizing E with
  | zero => exact False.elim hf
  | succ n ih =>
    cases n with
    | zero =>
      cases m with
      | zero => exact False.elim hg
      | succ m => exact ⟨B, g, f, hg, rfl⟩
    | succ n =>
      obtain ⟨V, s, t, hs, rfl⟩ := hf
      rw [← productCycle_assoc]
      apply oneProduct_regrade
      exact ⟨V, _, t, ih V s hs, rfl⟩

end CatLib.DavydovYetter.Bar
