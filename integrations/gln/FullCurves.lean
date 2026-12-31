/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:29:48 +08:00
-/
import integrations.gln.ArcTests
import integrations.gln.AffineChebotarev
import CatLib.FusionCategory.Frobenius.CurveSamples

/-! # Specializations detecting a finite quotient on a smaller open -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation External.Companion.Affine External.Companion.Affine.Jets
open HE FunctionFieldLFunctionRoots₂
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
open External.Companion External.Companion.Affine.NormalExtension Polynomial
variable {J k Q : Type} [Field k] [Finite k] [Finite J] [IsIntegrallyClosed (MvPolynomial J k)]
    {t : ℕ} [Fact t.Prime] [CharP k t] {f : J → k[X]} {D E : MvPolynomial J k}
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    {q : (NormalExtension.generic (MvPolynomial J k)).G →* Q}

local notation "R₀" => MvPolynomial J k
local notation "M₀" => NormalExtension.generic R₀
local notation "Ω₀" => Cl (RatFunc k)
omit [Finite Q] in
theorem all_classes (u : (M₀).Unramified E q) (c : Continuous q) (onto : Function.Surjective q)
    (b : ∃ d, Nonempty (Point E t d)) : ∀ a : Q, a ∈ ((u.classes t).lists b).forward := by
  intro a
  obtain ⟨g,h,e⟩ := (dense_affine u c onto b).exists_mem_open (isOpen_discrete {a})
    (Set.singleton_nonempty a)
  exact (Set.mem_singleton_iff.mp e) ▸ h

omit [Finite J] [DiscreteTopology Q] in
theorem onto_curve (u : (M₀).Unramified E q) (h : Spans (u.classes t) f)
    (C : Specialization q (Line.parameter f) Ω₀) : Function.Surjective C.map := by
  apply onto_of_classes
  intro a
  obtain ⟨d,x,hx,B,ev⟩ := h a
  obtain ⟨g,_,m⟩ := Line.value C u d B x ev
  exact ⟨g,m.trans hx⟩

omit [Finite J] [Finite k] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] in
theorem shrink_by (u : (M₀).Unramified E q) (b : R₀) : (M₀).Unramified (E*b) q := by
  rintro g ⟨L,_,y,h,e⟩
  rw [map_mul,map_mul] at h
  exact u _ ⟨L,inferInstance,y,left_ne_zero_of_mul h,e⟩

/-- Every geometric point can be sampled with any requested additive
jet on a curve that is surjective on the specified finite quotient. -/
theorem choose_curve (t : ℕ) [Fact t.Prime] [CharP k t]
    (u : (M₀).Unramified E q) (c : Continuous q) (onto : Function.Surjective q)
    (nz : E ≠ 0) (x : J → AlgebraicClosure k) (m : J → ℕ) (n : ℕ) :
    ∃ f : J → k[X], MvPolynomial.aeval f E ≠ 0 ∧ Pattern t n m f ∧
      (∃ a : AlgebraicClosure k, ∀ j, aeval a (f j) = x j) ∧
        ∃ C : Specialization q (Line.parameter f) Ω₀, Function.Surjective C.map := by
  obtain ⟨z,hz⟩ := geometric_sample t x
  obtain ⟨f,hf,sp,a⟩ := supply (all_classes u c onto (affine_point t nz))
    {z} (Finset.singleton_nonempty _) (by simp) m n
  obtain ⟨C⟩ := Line.realization c sp.good u
  exact ⟨f,sp.good,hf,hz f (a z (Finset.mem_singleton_self _)),C,onto_curve u sp C⟩

/-- A finite quotient defined on a smaller principal open extends to
D if it kills inertia over D on all full polynomial curves. -/
theorem unramified_of_lines (t : ℕ) [Fact t.Prime] [CharP k t]
    (u : (M₀).Unramified E q) (c : Continuous q) (onto : Function.Surjective q)
    (nz : E ≠ 0) (L : Subgroup Q) [L.Normal]
    (test : ∀ (f : J → k[X]), MvPolynomial.aeval f E ≠ 0 →
      ∀ C : Specialization q (Line.parameter f) Ω₀, Function.Surjective C.map →
        ∀ v, CurveMap.Good D (Line.parameter f) v →
          ∀ g ∈ (places k (RatFunc k)).inertia v, C.map g ∈ L) :
    (M₀).inertia D ⊆ (L.comap q : Set (M₀).G) := by
  have closed : IsClosed (L.comap q : Set (M₀).G) :=
    (isClosed_discrete (L : Set Q)).preimage c
  apply unramified_of_tests (H := L.comap q) (p := t) closed
  intro s hs m n b P hb e x hx
  obtain ⟨f,hf,pat,⟨a,ev⟩,C,full⟩ :=
    choose_curve t (shrink_by u b) c onto (mul_ne_zero nz hb) x m (n+1)
  rw [map_mul] at hf
  let N : OpenNormalSubgroup (GK (RatFunc k)) :=
    ⟨⟨L.comap C.map,(isOpen_discrete (L : Set Q)).preimage C.cont⟩,inferInstance⟩
  apply arc_test (N := N) C (Line.param_nonzero (right_ne_zero_of_mul hf)) e _ ev hx pat
    (test f (left_ne_zero_of_mul hf) C full)
  intro σ hσ g
  obtain ⟨z,eq,r⟩ := C.lift σ
  have hz : z ∈ L.comap q := by rw [Subgroup.mem_comap,eq]; exact hσ
  exact (r (g • s)).symm.trans (congrArg C.point (hs.conj g z hz))
open Lean in
run_cmd do
  for name in [``all_classes, ``choose_curve, ``arc_test,
      ``unramified_of_lines] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.TameLine
