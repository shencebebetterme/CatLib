/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 05:43:36 +08:00
-/
import integrations.gln.CurvePunctures
import integrations.gln.CurveKernels
import integrations.gln.LineDetection
import integrations.gln.AffineSystems
import CatLib.FusionCategory.Frobenius.ChartAction

/-! # All curve tests for the arithmetic power quotient

Rational curves handle interpolation and detection. Curves with
arbitrary constants handle the whole geometric kernel. The bound
on ramification only concerns inertia pulled back to curves.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion External.Companion.Affine Affine.NormalExtension Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
open scoped Classical
namespace Chart
variable {J k : Type} [Field k] [Finite k] [Finite J] {P : NormalExtension (MvPolynomial J k)}
  {D : MvPolynomial J k} {C : NormalExtension.Constants P k} {X : OpenChart C D}
  {H : Subgroup P.G} {r m t p ℓ : ℕ} [Fact t.Prime] [CharP k t]
  {φ : X.quotient H r ≃ₜ* X.quotient H r} (Y : OpenChart.Action X H r φ)
  (U : ArithmeticAction φ) (b : ∃ n : ℕ+, Nonempty (Point D t n))
  (labels : ∀ g : P.G, g^m ∈ H) (hr : 0 < m*r) (ne : ((m*r : ℕ) : k) ≠ 0)

omit [Finite J] in
include labels hr ne in
theorem polynomial : Line.PolynomialMaps (X.unramified.classes t) (Y.j U) := by
  intro f nz
  obtain ⟨T⟩ := Line.realization X.cont nz X.unramified
  refine ⟨⟨T.map,T.cont,Line.outside T X.unramified nz,
    ⟨?_,m*r,hr,ne,?_⟩,Line.value T X.unramified⟩⟩
  · intro v hv g hg
    rw [MonoidHom.comp_apply,Line.outside T X.unramified nz v hv g hg,map_one]
  intro v _ g h
  exact CurveMap.orders T (PadicSections.G.ratFunc_isFunField k)
    (Line.param_nonzero nz) (Y.orders U labels) v g h

omit [Finite J] in
theorem degrees :
    Line.PointDegrees (X.unramified.classes t) (U.right.comp (Y.j U)) :=
  C.classes X.unramified (fun z => (Y.right U _).trans (X.degree z))

theorem dense : Dense (((X.unramified.classes t).tests b).forward) :=
  dense_affine X.unramified X.cont X.onto b

include labels hr ne in
theorem detect :
    DetectingCurves U.embed (Y.j U '' ((X.unramified.classes t).tests b).forward)
      t (Nat.card k) U.lift :=
  (polynomial Y U labels hr ne).detect b (dense b) (Y.cont U) (Y.onto U) (degrees Y U)

variable [Fact p.Prime] [Fact ℓ.Prime] (hp : p ≠ t) (hl : ℓ ≠ t)

include hp hl labels hr in
theorem kernel :
    CurveKernel X.i (X.s H r) (Y.j U) ((X.unramified.classes t).tests b).forward
      p ℓ t (Nat.card k) := by
  unfold CurveKernel
  rw [X.ker_s]
  apply closure_mono
  apply SetLike.coe_subset_coe.mpr
  apply Subgroup.normalClosure_mono
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨X.kills H r x hx,?_⟩
  obtain ⟨g,hg,_,q⟩ := hx
  rw [map_pow,← q,← map_pow]
  exact CurveMap.puncture_of_curve X.unramified X.onto b hp hl (Y.orders U labels) hr
    X.cont C _ (fun z => (Y.right U _).trans (X.degree z)) (curve_pow hg r)

include hp hl labels hr ne in
theorem slicing :
    FiniteSlicing ((X.unramified.classes t).tests b) p ℓ (Y.j U) :=
  ((polynomial Y U labels hr ne).interpolation b hp hl).finite ⟨_,rfl⟩ (dense b)

end Chart

open Lean in
run_cmd do
  for name in [``Chart.polynomial, ``Chart.detect, ``Chart.kernel,
      ``Chart.slicing] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
