/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:52:36 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedScalars
public import CatLib.TensorCategory.Tannaka.IndependentUnit

/-! # Independence of the two scalar actions

Take a vector of independent scalars in a direct sum of units. If a
mixed coefficient with that vector vanishes, the filtered colimit
provides a common refinement. Its map to the direct sum is necessarily
epic. Consequently the covector must vanish. This proves that a family
independent over the ground field remains independent after applying
the vector-side scalar map into the mixed algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {K : Type*} [Field K] {C : Type*} [Category* C] [Abelian C]
    (F : C ⥤ ModuleCat K) [F.Additive] {T : C} {n : ℕ}
local notation "B" => (fun _ : Fin n => T)

/-- Action of a projection on a coordinate vector after applying F. -/
theorem project_coord (i j : Fin n) (x : F.obj T) :
    (F.map (biproduct.π B j)).hom ((F.map (biproduct.ι B i)).hom x) =
      if i = j then x else 0 := by
  change (F.map (biproduct.ι B i) ≫ F.map (biproduct.π B j)).hom x = _
  rw [← F.map_comp]
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

end

namespace Mixed
universe u
variable {K : Type u} [Field K] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]

variable (k : Type*) [Field k] [IsAlgClosed k] [Algebra k K] [Linear k C]
    [LocallyFinite k C] [Simple (𝟙_ C)] [F.Linear k] [PreservesFiniteColimits G]
    {n : ℕ}
local notation "B" => (fun _ : Fin n => 𝟙_ C)

/-- No new linear relations arise under the second scalar map. -/
theorem source_independent (b : Fin n → K) (hb : LinearIndependent k b) :
    LinearIndependent K (fun i => source F G (b i)) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  let x : F.obj (⨁ B) := ∑ i, (F.map (biproduct.ι B i)).hom ((ε F).hom (b i))
  have hx (i : Fin n) : (F.map (biproduct.π B i)).hom x = (ε F).hom (b i) := by
    simp only [x,map_sum,project_coord]
    simp
  let φ : Dual K (G.obj (⨁ B)) :=
    ∑ i, a i • (G.map (biproduct.π B i)).hom.dualMap (η G).hom
  have hφ : mixedCoeff F G _ x φ = 0 := by
    unfold φ
    simp only [map_sum,map_smul,← mixedCoeff_map,hx]
    exact ha
  obtain ⟨Z,z,f,hf,hg⟩ := mixedCoeff_vanish F G _ x φ hφ
  have : Epi f := by
    apply epi_of_independent_coords k F f z (η F).hom
    have eq (i : Fin n) : (η F).hom ((F.map (f ≫ biproduct.π B i)).hom z) = b i := by
      rw [F.map_comp,ModuleCat.hom_comp,LinearMap.comp_apply,hf,hx]
      exact (Functor.Monoidal.εIso F).toLinearEquiv.symm_apply_apply _
    exact (congrArg (fun v : Fin n → K => LinearIndependent k v) (funext eq)).mpr hb
  have he : φ = 0 := by
    apply LinearMap.ext
    intro y
    obtain ⟨w,rfl⟩ := (ModuleCat.epi_iff_surjective (G.map f)).mp inferInstance y
    exact LinearMap.congr_fun hg w
  have h := LinearMap.congr_fun he ((G.map (biproduct.ι B j)).hom ((ε G).hom 1))
  have one : (η G).hom ((ε G).hom 1) = 1 :=
    (Functor.Monoidal.εIso G).toLinearEquiv.symm_apply_apply _
  simp only [φ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.dualMap_apply,
    project_coord] at h
  rw [Finset.sum_eq_single j] at h
  · rw [ite_eq_left rfl] at h
    exact (mul_one (a j)).symm.trans ((congrArg (fun r : K => a j * r) one.symm).trans h)
  · intro i _ ne
    rw [ite_eq_right (Ne.symm ne), map_zero, smul_zero]
  · simp

end Mixed
end CatLib.MatrixCoefficient
