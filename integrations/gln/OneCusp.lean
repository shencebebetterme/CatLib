/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:50:32 +08:00
-/
import CatLib.FusionCategory.Frobenius.SheetCriterion
import integrations.gln.TripodWeights
import Lean.Util.CollectAxioms

/-! # A one-cusp splitting test for every positive power of Frobenius. -/

noncomputable section
namespace CatLib.Frobenius.Gln.Tripod
open Function Set PadicSections PadicSections.GrothendieckTeichmullerTheory
open CatLib.Frobenius.Pencil
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open External.Companion External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
open External.Companion.Weights Module

variable {ℓ p M : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {m : ProfiniteInt₃} {f : F2}

theorem Realized.test (r : Realized p m f) (hp : p.Prime) (ne : ℓ ≠ p) :
    Chart.Test κ p fx (act m f).toMonoidHom := by
  intro W _ _ _ β v L M pos c av s x fix det i
  obtain ⟨u,rfl⟩ := Chart.unit det
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ,t,d⟩ := (primeToMap_comparison (P := F2) hp).descend c (av.primary c)
  have q (g : F2) : τ (proj p g) = β g := DFunLike.congr_fun d g
  have x' : τ (proj p fx)^M = 1 := (congrArg (· ^ M) (q fx)).trans x
  have s' : Spanning τ v := fun S h => s S fun g => by rw [← q]; exact h _
  obtain ⟨l,_,b⟩ := r.zero_weights ne t s' fix pos x' fun g => by rw [q,q]; exact i g
  have z := b (Chart.of_lower l det)
  have eq : Set.range τ = Set.range β := by
    rw [← d]
    exact (primeToMap_surjective.range_comp τ).symm
  rwa [semisimple_iff_trace_separates,eq,← semisimple_iff_trace_separates] at z

def Tested (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ) (m : ProfiniteInt₃) (f : F2) : Prop :=
  ∀ k : ℕ, 0 < k → Chart.Test κ p fx (Pencil.power (act m f).toMonoidHom k)

theorem near_tested (hp : p.Prime) (ne : ℓ ≠ p) {U : Set F2} (o : IsOpen U)
    (u : 1 ∈ U) (M : ℕ) (pos : 0 < M) :
    ∃ m f, IsGrothendieckTeichmullerPair m f ∧ (∃ b, m = b^M) ∧ f ∈ U ∧
      Realized p m f ∧ Tested κ p m f := by
  obtain ⟨m,f,a,w,d,r,t⟩ := near_powers hp o u M pos
  refine ⟨m,f,a,w,d,r,fun k hk => ?_⟩
  obtain ⟨n,y,ry,e⟩ := t k hk
  have eq : Pencil.power (act m f).toMonoidHom k = (act n y).toMonoidHom :=
    MonoidHom.ext fun g => (power_iterate _ _ _).trans (e g).symm
  rw [eq]
  exact ry.test hp ne

open Lean in
run_cmd do
  for name in [``Realized.test, ``near_tested] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Tripod
