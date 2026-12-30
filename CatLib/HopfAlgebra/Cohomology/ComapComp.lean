/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Cohomology.Diagonal
public import CatLib.HopfAlgebra.Cohomology.Eval
public import CatLib.HopfAlgebra.Cohomology.Step.Comap

@[expose] public section
open CatLib

/-!
# Pullback of classes along composites

* `HopfCohomology.comapHom_comp` and `HopfCohomology.comapHom_id`:
  pullback is functorial.
-/

noncomputable section

universe u v

open CategoryTheory Abelian Limits
open scoped ModuleCat

namespace CatLib.HopfCohomology

variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]

section Pullback

variable {K Q : Type u} [Ring K] [HopfAlgebra k K] [Ring Q] [HopfAlgebra k Q]

/-- Pullback along a composite is the composite of the pullbacks. -/
theorem comapHom_comp (π : H →ₐc[k] Q) (j : K →ₐc[k] H) :
    comapHom (π.comp j) = (comapHom j).comp (comapHom π) := by
  refine YonedaAlgebra.algHom_ext k fun n f => ?_
  rw [AlgHom.comp_apply, comapHom, comapHom, comapHom, YonedaAlgebra.mapTo_of, YonedaAlgebra.mapTo_of,
    YonedaAlgebra.mapTo_of]
  congr 1
  let α := (ModuleCat.restrictScalarsComp' (ringHomOf j) (ringHomOf π) (ringHomOf (π.comp j))
    rfl).hom
  have hinv : (comapTrivialIso (π.comp j)).inv ≫ α.app (HopfCohomology.trivial k Q) =
      (comapTrivialIso j).inv ≫
        (ModuleCat.restrictScalars (ringHomOf j)).map (comapTrivialIso π).inv :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have hhom : (comapTrivialIso (π.comp j)).hom = α.app (HopfCohomology.trivial k Q) ≫
      (ModuleCat.restrictScalars (ringHomOf j)).map (comapTrivialIso π).hom ≫
        (comapTrivialIso j).hom :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have := comp_preservesFiniteLimits (ModuleCat.restrictScalars (ringHomOf π))
    (ModuleCat.restrictScalars (ringHomOf j))
  have := comp_preservesFiniteColimits (ModuleCat.restrictScalars (ringHomOf π))
    (ModuleCat.restrictScalars (ringHomOf j))
  have h := f.mapExactFunctor_comp_mk₀_natTransApp α
  rw [Ext.comp_mapExactFunctor] at h
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, hhom, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, h,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, hinv, ← Ext.mk₀_comp_mk₀]
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀_assoc]

/-- Pullback along the identity is the identity. -/
theorem comapHom_id :
    comapHom (BialgHom.id k H) = AlgHom.id k (HopfCohomology.CohomologyAlgebra k H) := by
  refine YonedaAlgebra.algHom_ext k fun n f => ?_
  rw [AlgHom.id_apply, comapHom, YonedaAlgebra.mapTo_of]
  congr 1
  let α := (ModuleCat.restrictScalarsId' (ringHomOf (BialgHom.id k H)) rfl).hom
  have hα : α.app (HopfCohomology.trivial k H) = (comapTrivialIso (BialgHom.id k H)).hom :=
    ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)
  have h := f.mapExactFunctor_comp_mk₀_natTransApp α
  rw [Ext.id_mapExactFunctor, hα] at h
  exact (congrArg (fun z => (Ext.mk₀ (comapTrivialIso (BialgHom.id k H)).inv).comp z
    (zero_add n)) h).trans (by
      rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp])

/-- Pullback commutes with polynomials. -/
theorem comapHom_classEval {ι : Type v} (π : H →ₐc[k] Q) (χ : ι → EvenClass k Q)
    (p : MvPolynomial ι k) :
    comapHom π (classEval χ p) = classEval (fun i => (χ i).comap π) p :=
  AlgHom.congr_fun (show (comapHom π).comp (classEval χ) = classEval (fun i => (χ i).comap π) from
    MvPolynomial.algHom_ext fun i => by
      rw [AlgHom.comp_apply, classEval_X, classEval_X, EvenClass.element_comap]) p

end Pullback

end CatLib.HopfCohomology

end
