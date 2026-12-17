/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:48:14 +08:00
-/
module

public import CatLib.ModularFunctor.SurfaceInvariants
public import Mathlib.Topology.UnitInterval

/-! # Extending a boundary isotopy along a collar -/

@[expose] public section
noncomputable section
namespace CatLib.ModularFunctor
open CategoryTheory Limits
open scoped unitInterval

universe u
variable (S : TopCat.{u})

/-- A jointly continuous family of homeomorphisms, with jointly continuous
inverse, acts along a collar and preserves height. -/
def collarIsotopy (h : unitInterval → S ≃ₜ S)
    (fwd : Continuous (fun p : unitInterval × S => h p.1 p.2))
    (bwd : Continuous (fun p : unitInterval × S => (h p.1).symm p.2)) :
    (unitInterval × S) ≃ₜ (unitInterval × S) where
  toFun p := (p.1, h p.1 p.2)
  invFun p := (p.1, (h p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk fwd
  continuous_invFun := continuous_fst.prodMk bwd

/-- At height `t` the boundary inclusion sends `x` to `(t,x)`. -/
def collarSlice (t : unitInterval) : S ⟶ TopCat.of (unitInterval × S) :=
  TopCat.ofHom ⟨fun x => (t,x), continuous_const.prodMk continuous_id⟩

variable {S} (h : unitInterval → S ≃ₜ S)
    (fwd : Continuous (fun p : unitInterval × S => h p.1 p.2))
    (bwd : Continuous (fun p : unitInterval × S => (h p.1).symm p.2))
    (atZero : h 0 = Homeomorph.refl S)

/-- On a space already presented as a core with an attached boundary collar,
a boundary isotopy extends over the whole space by fixing the core. -/
def collaredBoundaryExtension {K : TopCat.{u}} (j : S ⟶ K) :
    pushout j (collarSlice S 0) ≅ pushout j (collarSlice S 0) := by
  let e := TopCat.isoOfHomeo (X := TopCat.of (unitInterval × S)) (Y := TopCat.of (unitInterval × S))
    (collarIsotopy S h fwd bwd)
  have fixes : collarSlice S 0 ≫ e.hom = 𝟙 S ≫ collarSlice S 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    change ((0 : unitInterval), h 0 x) = (0,x)
    simp [atZero]
  exact asIso (pushout.map j (collarSlice S 0) j (collarSlice S 0) (𝟙 K) e.hom (𝟙 S)
    (by simp) fixes)

/-- Gluing along the outer edge at height one is unchanged, up to
homeomorphism, after reparametrizing by the endpoint of the isotopy. -/
def gluingHomeomorphOfCollarIsotopy {K N : TopCat.{u}} (j : S ⟶ K) (m : S ⟶ N) :
    let i := collarSlice S 1 ≫ pushout.inr j (collarSlice S 0)
    (pushout i ((TopCat.isoOfHomeo (h 1)).hom ≫ m) : TopCat) ≃ₜ (pushout i m : TopCat) := by
  intro i
  let a : S ≅ S := TopCat.isoOfHomeo (h 1)
  let e := collaredBoundaryExtension h fwd bwd atZero j
  refine TopCat.homeoOfIso (asIso (pushout.map i (a.hom ≫ m) i m e.hom (𝟙 N) a.hom ?_ (by simp)))
  dsimp [i, e, collaredBoundaryExtension]
  simp only [Category.assoc, pushout.map, pushout.inr_desc]
  rw [← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ pushout.inr j (collarSlice S 0))
  rfl

end CatLib.ModularFunctor
