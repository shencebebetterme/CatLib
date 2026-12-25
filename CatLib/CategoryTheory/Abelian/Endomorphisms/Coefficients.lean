/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:13:44 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Endomorphisms.Cofree
public import Mathlib.RingTheory.Finiteness.Projective

/-! # Testing the coaction for a finite projective coefficient

For a finite projective module, the functionals split the identity
into a finite sum of rank-one maps. This works in any additive target.
-/

@[expose] public section
noncomputable section
namespace CatLib.Endomorphisms
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

universe u v w
variable {R : Type u} [Ring R] {C D : Type*} [Category* C] [Category.{u} D] [Abelian C] [Abelian D]
  {L : ModuleCat.{u} R ⥤ C} {U : C ⥤ ModuleCat.{u} R} {H J : C ⥤ D}
local notation "M" => ModuleCat.of R R
local notation "P" => CategoryTheory.Functor.obj L (M)

variable (G : ModuleCat.{u} R ⥤ D) [G.Additive]

theorem detects_of_projective (V : ModuleCat.{u} R) [Module.Finite R V] [Module.Projective R V] :
    Detects G V := by
  classical
  obtain ⟨n, f, g, _, _, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R V
  let x (i : Fin n) : V ⟶ (M) := ModuleCat.ofHom ((LinearMap.proj i).comp g)
  let y (i : Fin n) : (M) ⟶ V := ModuleEilenbergWatts.element (X := V) (f (Pi.single i 1))
  have e : ∑ i, x i ≫ y i = 𝟙 V := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun v => ?_
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    change ∑ i, g v i • f (Pi.single i 1) = v
    simp_rw [← map_smul, ← map_sum]
    have s : ∑ i, g v i • Pi.single i (1 : R) = g v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [s]
    exact DFunLike.congr_fun h v
  intro Y a b hab
  have eq : ∑ i, G.map (x i) ≫ G.map (y i) = 𝟙 (G.obj V) := by
    simp_rw [← G.map_comp]
    rw [← G.map_sum, e, G.map_id]
  rw [← comp_id a, ← comp_id b, ← eq, Preadditive.comp_sum, Preadditive.comp_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← assoc, hab, assoc]

variable (b : U ⊣ L) [U.Faithful] [L.Additive] [H.Additive]
  [PreservesColimitsOfSize.{u,u} (L ⋙ H)] [PreservesFiniteLimits H]
  (k : Type*) [CommRing k] [Linear k D] (H)

/-- Only the coefficient of the adjunction at the cogenerator is
required to be finite projective. -/
def finiteCoefficientEquiv [Module.Finite R (U.obj (L.obj (ModuleCat.of R R)))]
    [Module.Projective R (U.obj (L.obj (ModuleCat.of R R)))] :
    End H ≃ₐ[k] commutant k H (P) :=
  injectiveEquiv H b k (detects_of_projective _ _)

end CatLib.Endomorphisms
