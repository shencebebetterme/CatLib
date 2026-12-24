/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:25:56 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective

/-! # Exactness of Hom into a complex restricted along an augmentation (GHS Lemma 5.6)
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D : Type*} [Category* C] [Category* D] {U : C ⥤ D}
  {X Y Z : C}

namespace AugmentedScalars
universe v
variable {k A : Type*} [DivisionRing k] [Ring A] (ε : A →+* k)
  {X Y Z : ModuleCat.{v} k}
local notation "U" => ModuleCat.restrictScalars ε

/-- A single linear generalized inverse works simultaneously for all sources. -/
theorem splitting (f : X ⟶ Y) : ∃ s : Y ⟶ X, f ≫ s ≫ f = f := by
  obtain ⟨p, hp⟩ := f.hom.rangeRestrict.exists_rightInverse_of_surjective
    f.hom.range_rangeRestrict
  obtain ⟨q, hq⟩ := f.hom.range.subtype.exists_leftInverse_of_injective
    f.hom.range.ker_subtype
  refine ⟨ModuleCat.ofHom (p.comp q), ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  change f.hom (p (q (f.hom x))) = f.hom x
  have e : q (f.hom x) = f.hom.rangeRestrict x :=
    LinearMap.congr_fun hq (f.hom.rangeRestrict x)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hp (f.hom.rangeRestrict x))

/-- Apply at each position of the complex, including the terminal zero.
The algebra, the source module, and the vector spaces can be infinite dimensional. -/
theorem hom_exact (M : ModuleCat.{v} A) (f : X ⟶ Y) (g : Y ⟶ Z)
    (e : Function.Exact f.hom g.hom) :
    Function.Exact (fun h : M ⟶ (U).obj X => h ≫ (U).map f)
      (fun h : M ⟶ (U).obj Y => h ≫ (U).map g) := by
  intro h
  constructor
  · intro z
    obtain ⟨s, hs⟩ := splitting f
    refine ⟨h ≫ (U).map s, ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
    change f.hom (s.hom (h.hom x)) = h.hom x
    have hx : g.hom (h.hom x) = 0 := congrArg (fun u => u.hom x) z
    obtain ⟨y, hy⟩ := (e _).mp hx
    rw [← hy]
    exact congrArg (fun u => u.hom y) hs
  · rintro ⟨l, rfl⟩
    exact ModuleCat.hom_ext (LinearMap.ext fun x => e.apply_apply_eq_zero (l.hom x))

end AugmentedScalars

end CatLib
