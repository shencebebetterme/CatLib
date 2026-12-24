/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:14:55 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Xi
public import CatLib.TensorCategory.DavydovYetter.Duality
public import CatLib.CategoryTheory.Homological.Relative.DualityClass
public import CatLib.CategoryTheory.Homological.Relative.ConnectingClass
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The explicit cochain duality realizes relative Ext duality
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}
variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [RigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) (A B : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (m n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "J" => 𝟙_ (RelativeCenter F)

/-- Restriction of the projection and evaluation formula to cocycles. -/
def xiCycles : cycles k p A B n ≃ₗ[k] cycles k p (A ⊗ ᘁB) (J) n :=
  (xi k p A B n).ofSubmodules _ _ (by
    ext t
    obtain ⟨s, rfl⟩ := (xi k p A B n).surjective t
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    change d k p A B n s = 0 ↔ d k p (A ⊗ ᘁB) (J) n (xi k p A B n s) = 0
    rw [xi_d]
    exact EmbeddingLike.map_eq_zero_iff.symm)

theorem toUnit_classOf (t : cycles k p A B n) :
    toUnit k p A B n (classOf k p A B n t) =
      classOf k p (A ⊗ ᘁB) (J) n (xiCycles k p A B n t) := by
  obtain ⟨x, rfl⟩ := (cyclesEquiv k p A B n).surjective t
  obtain ⟨y, hy⟩ := (cyclesEquiv k p (A ⊗ ᘁB) (J) n).surjective
    (xiCycles k p A B n (cyclesEquiv k p A B n x))
  rw [← hy, ← cohomologyEquiv_classOf, ← cohomologyEquiv_classOf]
  have h : barDuality k p A B n x.val = y.val := by
    apply (comparison k p n _ _).injective
    rw [← xi_comparison]
    have hh := congrArg Subtype.val hy.symm
    exact hh
  rw [barDuality_apply] at h
  have hxy := CatLib.Bar.toUnit_classOf p.adjunction k A B n (projectRight p (ᘁB)) x y h
  have hx := (cohomologyEquiv k p A B n).symm_apply_apply ((R A).classOf k B n x)
  apply congrArg (cohomologyEquiv k p (A ⊗ ᘁB) (J) n)
  exact (congrArg (CatLib.Bar.toUnit p.adjunction k A B n) hx).trans hxy

/-- The isomorphism of (51) is induced by the explicit (52). -/
theorem homologyMap_xi (x : H A B n) :
    HomologicalComplex.homologyMap (xiIso k p A B).hom n x = toUnit k p A B n x := by
  obtain ⟨t, rfl⟩ := classOf_surjective k p A B n x
  rw [toUnit_classOf]
  exact CochainOf.map_classOf _ (square k p A B) _ (square k p (A ⊗ ᘁB) (J)) n
    (xiIso k p A B).hom t (xiCycles k p A B n t) rfl

end CatLib.DavydovYetter.Bar
