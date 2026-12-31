/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:16:36 +08:00
-/
import integrations.gln.Main
import integrations.gln.PointCurves
import CatLib.FusionCategory.Frobenius.CyclicWeights

/-! # No invariant first cohomology from a single good point -/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Weights
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000


namespace AffineCurve

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ A V} {i : M →* A} (C : AffineCurve i p)


def Good (g : A) : Prop :=
  ∃ v : P C.k C.K, v ∉ C.cut ∧ ∃ s : ClosureValuationSubring C.K, below s = v.val ∧
    ∃ a, FrobAt a s ∧ C.map a = g

variable [T2Space A] [IsTopologicalGroup A] [CompactSpace A]
  [CompactSpace M] [T2Space M] (N : NormalInclusion i)

theorem vanishing (hp : ℓ ≠ p) {g : A} (h : C.Good g) : Vanish N κ.toRingHom g := by
  intro W _ _ _ σ c u x inv
  obtain ⟨v,hv,s,hs,a,z,rfl⟩ := h
  have b : C.Bounded σ 1 :=
    ⟨v,hv,s,hs,a,z,by rw [one_pow]; exact u⟩
  have f := compact_coefficients c
  have := C.finite_first N hp c f
  obtain ⟨F⟩ := C.frobenius hp
  by_contra ne
  have rt : 1 ∈ (C.h1 N c F).charpoly.roots :=
    (root_iff _ _).mpr (eigenvalue_of_vector (v := x)
      ⟨End.mem_eigenspace_iff.mpr (by rw [one_smul]; exact inv _),ne⟩)
  have k := F.mixed_bound N curveTheorems hp c f zero_le_one b _ rt
  rw [norm_one,one_pow,mul_one] at k
  exact (show 1 < (Nat.card C.k : ℝ) by exact_mod_cast Finite.one_lt_card (α := C.k)).not_ge k

end AffineCurve

open Lean in
run_cmd do
  for name in [``AffineCurve.vanishing] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
