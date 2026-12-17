/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:01:32 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Restriction
public import CatLib.HopfAlgebra.FiniteModuleRep.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-! # From copies of the regular representation to a free module

The last step of EGNO 6.2.6 works for any algebra homomorphism. The two
regular modules may be represented by isomorphic small vector spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u v w
variable (k : Type u) [Field k] {B : Type v} {H : Type w}
    [Ring B] [Algebra k B] [Ring H] [Algebra k H]

section Coordinates
variable {X Y : FiniteModuleRep k B} {n : ℕ} (e : X ≅ ⨁ fun _ : Fin n => Y)

/-- Coordinates on the underlying vector space of a sum of n copies. -/
def sumCoordinates : X.V ≃ₗ[k] (Fin n → Y.V) :=
  let V := fun _ : Fin n => Y
  let U := forget k B
  (U.mapIso e ≪≫ U.mapBiproduct V ≪≫ ModuleCat.biproductIsoPi (U.obj ∘ V)).toLinearEquiv

theorem sumCoordinates_apply (x : X.V) (i : Fin n) :
    sumCoordinates k e x i = (e.hom ≫ biproduct.π (fun _ : Fin n => Y) i).hom.hom x := by
  let V := fun _ : Fin n => Y
  let U := forget k B
  let W := U.obj ∘ V
  have hp : (U.mapIso e ≪≫ U.mapBiproduct V ≪≫ ModuleCat.biproductIsoPi W).hom ≫
      ModuleCat.ofHom (LinearMap.proj i : (∀ j, W j) →ₗ[k] W i) =
      U.map (e.hom ≫ biproduct.π V i) := by
    erw [← ModuleCat.biproductIsoPi_inv_comp_π, Iso.trans_hom, Iso.trans_hom, Category.assoc,
      Category.assoc, Iso.hom_inv_id_assoc, Functor.mapBiproduct_hom, biproduct.lift_π,
      Functor.map_comp, Functor.mapIso_hom]
  exact congrArg (fun t => ModuleCat.Hom.hom t x) hp

theorem sumCoordinates_action (b : B) (x : X.V) (i : Fin n) :
    sumCoordinates k e (X.ρ b x) i = Y.ρ b (sumCoordinates k e x i) := by
  rw [sumCoordinates_apply, sumCoordinates_apply]
  exact (e.hom ≫ biproduct.π (fun _ : Fin n => Y) i).comm b x

end Coordinates

/-- If the restricted regular H-module is n copies of the regular B-module,
the same coordinates give a B-linear equivalence H ≃ Bⁿ. -/
theorem free_of_regular_iso (f : B →ₐ[k] H) (X : FiniteModuleRep k H) (Y : FiniteModuleRep k B)
    (x : X.V) (y : Y.V) (hx : Function.Bijective (X.eval x)) (hy : Function.Bijective (Y.eval y))
    {n : ℕ} (e : Nonempty ((restrict k f).obj X ≅ ⨁ fun _ : Fin n => Y)) :
    letI := Module.compHom H f.toRingHom
    Nonempty (H ≃ₗ[B] (Fin n → B)) := by
  let := Module.compHom H f.toRingHom
  obtain ⟨i⟩ := e
  let u := LinearEquiv.ofBijective (X.eval x) hx
  let v := LinearEquiv.ofBijective (Y.eval y) hy
  let t := sumCoordinates k (X := (restrict k f).obj X) (Y := Y) i
  let d : H ≃ₗ[k] (Fin n → B) :=
    (u.trans t).trans (LinearEquiv.piCongrRight fun _ => v.symm)
  refine ⟨{ d.toAddEquiv with map_smul' := ?_ }⟩
  intro b a
  ext j
  change v.symm (sumCoordinates k (X := (restrict k f).obj X) i (X.ρ (f b * a) x) j) =
    b * v.symm (sumCoordinates k (X := (restrict k f).obj X) i (X.ρ a x) j)
  have hu : X.ρ (f b * a) x = ((restrict k f).obj X).ρ b (X.ρ a x) := by rw [map_mul]; rfl
  rw [hu, sumCoordinates_action]
  apply v.injective
  rw [LinearEquiv.apply_symm_apply]
  have hv (z : B) : v (b * z) = Y.ρ b (v z) := by
    change Y.ρ (b * z) y = Y.ρ b (Y.ρ z y)
    rw [map_mul]
    rfl
  rw [hv, LinearEquiv.apply_symm_apply]

end CatLib.FiniteModuleRep
