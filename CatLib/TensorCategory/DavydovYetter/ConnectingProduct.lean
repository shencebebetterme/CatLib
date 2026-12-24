/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:40:08 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Extension
public import CatLib.TensorCategory.DavydovYetter.YonedaProduct
public import CatLib.TensorCategory.DavydovYetter.CycleAssociativity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The extension product is the connecting map

The two signs in FGS Corollary 4.17 cancel on cochains, leaving
an unsigned concatenation with the crossing defect of a section.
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
  (p : HopfDouble.Relative F) {A B E : RelativeCenter F} (N : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
local notation "pc" => CatLib.Bar.precompClass (Comonad.ε (comonad p)) k N
local notation "e" => fun X n => cohomologyEquiv k p X N n
variable {i : A ⟶ B} {q : B ⟶ E} (h : AllowableExact (RelativeCenter.forget F) i q)
variable (s : E.1 ⟶ B.1) (hs : s ≫ q.f = 𝟙 E.1)

section

variable {m n : ℕ}

/-- Identify the homology modules in two equal degrees. -/
def regrade (A : RelativeCenter F) (u : m = n) : H A N m ≃ₗ[k] H A N n :=
  u ▸ LinearEquiv.refl _ _

theorem regrade_comparison (u : m = n) (x : (R A).relativeExt (L A) k N m) :
    e A n (Augmented.regrade k (R A) N u x) = regrade k p N A u (e A m x) := by
  subst n
  rfl

theorem regrade_classOf (u : m = n) (f : cycles k p A N m) :
    regrade k p N A u (classOf k p A N m f) =
      classOf k p A N n (regradeCycle k p A N u f) := by
  subst n
  rfl

theorem regradeCycle_apply (u : m = n) (f : cycles k p A N m) :
    (regradeCycle k p A N u f).val.val = reindex u f.val.val := by
  subst n
  rfl

end

/-- The formula for the connecting homomorphism in all degrees. -/
theorem connect_yoneda (x : H A N n) :
    connect k p N n h x =
      (-1 : ℤ)^n • regrade k p N E (Nat.one_add n)
        (yoneda k p E A N 1 n (extensionClass k p h) x) := by
  obtain ⟨y, rfl⟩ := (e A n).surjective x
  rw [extensionClass, yoneda_comparison, ← regrade_comparison]
  change e E (n+1) (h.connect p.adjunction k N n ((e A n).symm ((e A n) y))) = _
  rw [LinearEquiv.symm_apply_apply, h.connect_yoneda, map_zsmul]
  rfl

/-- A representative in degree `n+1` using any underlying splitting. -/
def connectCycle (f : cycles k p A N n) : cycles k p E N (n+1) :=
  (-1 : ℤ)^n • regradeCycle k p E N (Nat.one_add n)
    (productCycle k p E A N 1 n (extensionCycle k p h s hs) f)

theorem connect_classOf (f : cycles k p A N n) :
    connect k p N n h (classOf k p A N n f) =
      classOf k p E N (n+1) (connectCycle k p N n h s hs f) := by
  rw [connect_yoneda, ← classOf_extensionCycle k p h s hs, yoneda_classOf,
    regrade_classOf, connectCycle, map_zsmul]

omit [MonoidalCategory C] [F.Monoidal] [MonoidalPreadditive D] [LeftRigidCategory C]
  [RigidCategory D] in
private theorem reindex_back {m n : ℕ} {P R' Q : D} (u : m = n)
    (f : Family F m P R' Q) (v : n = m) (z : ℤ) :
    reindex v (z • reindex u f) = z • f := by
  subst n
  rfl

/-- On actual cocycles, the signs in (54) and Corollary 4.17 cancel. -/
theorem connectCycle_apply (f : cycles k p A N n) :
    (connectCycle k p N n h s hs f).val.val =
      concat f.val.val (extensionCycle k p h s hs).val.val := by
  change (-1 : ℤ)^n • (regradeCycle k p E N (Nat.one_add n)
    (productCycle k p E A N 1 n (extensionCycle k p h s hs) f)).val.val = _
  rw [regradeCycle_apply, productCycle_apply, signedConcat, reindex_back, mul_one,
    smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

end CatLib.DavydovYetter.Bar
