/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:36:52 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.ProductCycle
public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.CategoryTheory.Homological.Bar.ResolutionIndependence
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The relative Yoneda product on Davydov–Yetter cohomology

Transport the bilinear product of relative Ext along the comparison.
The representative calculation shows that equation (54) is exactly
the signed juxtaposition formula of FGS Theorem 4.12.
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

/-- Composition in the order of the input blocks, first `g`, then `f`. -/
def yoneda : H A B m →ₗ[k] H B E n →ₗ[k] H A E (m+n) :=
  let y := Augmented.yonedaLinear k (L A) (L B) E m n
  let e := (cohomologyEquiv k p A E (m+n)).toLinearMap
  let a := (cohomologyEquiv k p A B m).symm.toLinearMap
  let b := (cohomologyEquiv k p B E n).symm.toLinearMap
  { toFun := fun x => e.comp ((y (a x)).comp b)
    map_add' := fun x x' => by
      ext z
      change e (y (a (x+x')) (b z)) = e (y (a x) (b z)) + e (y (a x') (b z))
      rw [map_add, map_add, LinearMap.add_apply, map_add]
    map_smul' := fun r x => by
      ext z
      change e (y (a (r • x)) (b z)) = r • e (y (a x) (b z))
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul] }

theorem yoneda_comparison (x : (R A).relativeExt (L A) k B m)
    (y : (R B).relativeExt (L B) k E n) :
    yoneda k p A B E m n (cohomologyEquiv k p A B m x) (cohomologyEquiv k p B E n y) =
      cohomologyEquiv k p A E (m+n) (Augmented.yoneda k (L A) (L B) x y) := by
  change cohomologyEquiv k p A E (m+n) (Augmented.yoneda k (L A) (L B)
    ((cohomologyEquiv k p A B m).symm _) ((cohomologyEquiv k p B E n).symm _)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- The signed block formula on representatives gives the relative
Yoneda product of their cohomology classes. -/
theorem yoneda_classOf (g : cycles k p A B m) (f : cycles k p B E n) :
    yoneda k p A B E m n (classOf k p A B m g) (classOf k p B E n f) =
      classOf k p A E (m+n) (productCycle k p A B E m n g f) := by
  let := comonad_additive p
  obtain ⟨g, rfl⟩ := (cyclesEquiv k p A B m).surjective g
  obtain ⟨f, rfl⟩ := (cyclesEquiv k p B E n).surjective f
  rw [productCycle_comparison, ← cohomologyEquiv_classOf, ← cohomologyEquiv_classOf,
    ← cohomologyEquiv_classOf, yoneda_comparison]
  congr 1
  exact Augmented.yoneda_classOf k (L A) (L B) g f
    (CatLib.Bar.yonedaLift (G) m g.val g.property)

end CatLib.DavydovYetter.Bar
