/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:38:14 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.GradedYoneda
public import CatLib.TensorCategory.Center.RelativeRigid
public import CatLib.CategoryTheory.Homological.Relative.GradedCommutativity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Graded commutativity on Davydov–Yetter cohomology

Transport the tensor-grid calculation for relative Ext, using both
identifications of the product on cocycles and cohomology.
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
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

theorem regradeClass_comparison {i j : ℕ} (h : i = j)
    (x : CatLib.Bar.relativeExt p.adjunction A k B i) :
    regradeClass k p A B h (cohomologyEquiv k p A B i x) =
      cohomologyEquiv k p A B j (Augmented.regrade k (R A) B h x) := by
  subst j
  rfl

/-- The graded commutativity in FGS §4.4, in all bidegrees. -/
theorem graded_commutative (x : H (J) (J) m) (y : H (J) (J) n) :
    regradeClass k p (J) (J) (Nat.add_comm m n) (yoneda k p (J) (J) (J) m n x y) =
      (-1 : ℤ)^(m*n) • yoneda k p (J) (J) (J) n m y x := by
  obtain ⟨x, rfl⟩ := (cohomologyEquiv k p (J) (J) m).surjective x
  obtain ⟨y, rfl⟩ := (cohomologyEquiv k p (J) (J) n).surjective y
  rw [yoneda_comparison, yoneda_comparison, regradeClass_comparison]
  exact (congrArg (cohomologyEquiv k p (J) (J) (n+m))
    (CatLib.Bar.graded_commutative p.adjunction k x y)).trans (map_zsmul _ _ _)

end CatLib.DavydovYetter.Bar
