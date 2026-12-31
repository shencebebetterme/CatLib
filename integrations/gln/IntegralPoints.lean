/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:26:52 +08:00
-/
import integrations.gln.ConnectedPoints
import CatLib.FusionCategory.Frobenius.FunctionDomains

/-! # Algebraizing the prime-to-characteristic refinement -/

noncomputable section
open Function Set NonPolarizableAndCovers
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.ComplexPoints
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

open Topology Arrangement Arrangement.Diagonal
variable {A Z : Type} [CommRing A] [Algebra ℂ A] [TopologicalSpace Z]

theorem descend_function [Algebra.Smooth ℂ A] (p : C(Z,Pts A))
    (v : IsQuotientMap p)
    {x : C(Z,ℂ)} (h : x ∈ IntFun p) (eq : FactorsThrough x p) :
    ∃ b, pull p b = x := by
  let j : C(Pts A, Pts A) := ⟨Pts.res (A := A) (B := A),Pts.continuous_res⟩
  let d := ContinuousMap.compRightAlgHom ℂ ℂ p
  have inj : Injective d.toRingHom := by
    intro u w e
    exact ContinuousMap.ext fun a => by
      obtain ⟨z,rfl⟩ := v.surjective a
      exact DFunLike.congr_fun e z
  have ir : (v.lift x eq) ∈ IntFun j := by
    change (pull j).IsIntegralElem _
    apply RingHom.IsIntegralElem.of_map (g := d.toRingHom) inj
    rw [show d.toRingHom _ = x from v.lift_comp x eq]
    exact h
  obtain ⟨b,e⟩ := ((riemannExistence_holds.2.2 A A inferInstance inferInstance).2 _).mp ir
  exact ⟨b,(congrArg d e).trans (v.lift_comp x eq)⟩

variable {n : ℕ} {q : C(Z,Space n)} {U : Type} [Group U] [MulAction U Z]

def pointLocus (q : C(Z,Space n)) :
    let _ := baseConstants q; C(Z,Pts (baseFunctions q)) :=
  let _ := baseConstants q
  ⟨atBase q,continuous_induced_rng.mpr (continuous_pi fun a => a.val.continuous)⟩

theorem model [Nonempty Z] [Finite U] (positive : 0 < n)
    (C : IsQuotientCoveringMap q U) : PointModel q := by
  let _ := baseConstants q
  let _ := functionConstants q
  let h := coordinates q positive C.surjective
  let E : Space n ≃ₜ Pts (baseFunctions q) := (config h).symm
  have e : ⇑(pointLocus q) = E ∘ q :=
    funext fun z => ((config h).symm_apply_eq.mpr (at_config q positive C.surjective z).symm).symm
  have cov : IsCoveringMap (pointLocus q) := e.symm ▸ C.isCoveringMap.homeomorph_comp E
  have sur : Surjective (pointLocus q) := e.symm ▸ E.surjective.comp C.surjective
  have fin (a) : Finite ((pointLocus q) ⁻¹' {a}) := by
    rw [e,preimage_comp,show E ⁻¹' {a} = {E.symm a} from Set.ext (fun _ => E.eq_symm_apply.symm)]
    let u := C.fiberEquivGroup (Travel.pick C (E.symm a))
    exact Finite.of_injective _ u.injective
  have smooth : Algebra.Smooth ℂ (baseFunctions q) := h.smooth
  obtain ⟨_,f,t⟩ := riemannExistence_holds.1 (baseFunctions q) Z (pointLocus q) cov fin
  refine ⟨?_,t.bijective,?_⟩
  · apply RingHom.finiteType_algebraMap.mp
    exact f.finiteType.comp (RingHom.finiteType_algebraMap.mpr
      (inferInstance : Algebra.FiniteType ℂ (baseFunctions q)))
  intro x m r
  have v : IsQuotientMap (pointLocus q) := cov.isOpenMap.isQuotientMap cov.continuous sur
  obtain ⟨b,z⟩ := descend_function (pointLocus q) v (x := x) m (fun {u w} eq => r _ _ (by
    rw [e] at eq
    exact E.injective eq))
  exact (show b.val = x from z) ▸ b.property

open Lean in
run_cmd do
  for name in [``descend_function, ``model, ``PointModel.domain] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.ComplexPoints
