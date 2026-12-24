/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:58:10 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.DimensionShift
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Products of one-cocycles represent all positive-degree classes

The equality in FGS Lemma 4.11 holds in cohomology. The intermediate
coefficients are syzygies. Each factor is an actual cocycle and
the product uses the signed block formula of Theorem 4.12.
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

/-- A product of exactly as many degree-one cocycles as the degree.
At each step allow an arbitrary intermediate central coefficient. -/
def OneProduct : (n : ℕ) → (E : RelativeCenter F) → cycles k p A E n → Prop
  | 0, _, _ => False
  | 1, _, _ => True
  | n+2, E, f => ∃ (B : RelativeCenter F) (g : cycles k p A B (n+1))
      (t : cycles k p B E 1), OneProduct (n+1) B g ∧
        f = productCycle k p A B E (n+1) 1 g t

/-- FGS Lemma 4.11 up to coboundary. -/
theorem oneProduct_representative (hn : 0 < n) (x : H A E n) :
    ∃ f : cycles k p A E n, OneProduct k p A n E f ∧ classOf k p A E n f = x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction n generalizing E with
  | zero =>
    obtain ⟨f, rfl⟩ := classOf_surjective k p A E 1 x
    exact ⟨f, True.intro, rfl⟩
  | succ n ih =>
    obtain ⟨y, rfl, _⟩ := factor k p A E (n+1) 1 Nat.one_pos x
    obtain ⟨f, rfl⟩ := classOf_surjective k p _ E 1 y
    obtain ⟨g, hg, eq⟩ := ih (syzygy p A (n+1)) (by omega) (universal k p A (n+1))
    rw [← eq, yoneda_classOf]
    exact ⟨_, ⟨_, g, f, hg, rfl⟩, rfl⟩

theorem oneProduct_mod_boundary (hn : 0 < n) (f : cycles k p A E n) :
    ∃ g : cycles k p A E n, OneProduct k p A n E g ∧
      classOf k p A E n (f - g) = 0 := by
  obtain ⟨g, hg, eq⟩ := oneProduct_representative k p A E n hn (classOf k p A E n f)
  exact ⟨g, hg, by rw [map_sub, eq, sub_self]⟩

end CatLib.DavydovYetter.Bar
