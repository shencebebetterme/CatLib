/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 08:27:36 +08:00
-/
import integrations.gln.UnramifiedLift

/-! # Simultaneous Frobenius on the geometric field of a tame cover -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Evaluation
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {K E : Type} [Field K] [Field E] [Algebra K E] [IsAlgClosed K]
variable [Algebra (RatFunc K) E] [IsScalarTower K (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [Algebra.IsSeparable (RatFunc K) E]
variable {p n : ℕ} {B : Type} {b : B → K}
variable {I Q : Type} [Finite B] [Finite I] [Finite Q] [Fact p.Prime] [CharP K p]
    {a : I → K} {φ : K →+* K}

def sampleBound (p n : ℕ) (B : Type) :=
  n * (Nat.card (Option B) * n * ((p+p)*n))

theorem same_lift
    (ctrl : Control p n (centers b) a φ) (H : Bounds K E p n b)
    (P : Bounds.Points E b a) (inj : Function.Injective a)
    (size : sampleBound p n B < Nat.card I)
    (q : I → Q) (small : Nat.card Q ≤ n)
    (σ : I → ConstantPreservingAut₃ K E) (lifts : ∀ i, Lift (σ i) φ)
    (acts : ∀ i, ∀ z ∈ (P.w i).val,
      value (curve K E) (P.w i) ((σ i).σ z) = φ (value (curve K E) (P.w i) z))
    (compat : ∀ i j, q i = q j → ∀ z, (σ i).σ z = (σ j).σ z) :
    ∀ i j, ∀ z : E, (σ i).σ z = (σ j).σ z := by
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have fixed (i) : φ (b i) = b i := ctrl.2.1 (some i)
  have big : Nat.card Q * (Nat.card (Option B) * n * ((p+p)*n)) < Nat.card I :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ small) size
  have act (i j) (e : q i = q j) (z : E) (m : z ∈ H.marks.level n) :
      (H.samples P).ev ((σ j).σ.toRingHom z) i = φ ((H.samples P).ev z i) := by
    change value _ _ ((σ j).σ z) = _
    rw [← compat i j e]
    exact acts i z (H.regular_at (P.free i) m)
  obtain ⟨k,e⟩ := ctrl.simultaneous (H.samples P)
    (power_expansion p) ⟨none,rfl⟩ q (fun i => (σ i).σ.toRingHom) (fun i => (lifts i).fix)
    (fun i => (lifts i).stable H fixed) act big (fun s h => H.separates P inj s h)
  have eq (i) := (lifts i).unique (lifts k) (P.locates i) (H.ordinary _ (P.free i))
    (ctrl.1 i)
    ((lifts i).fixes_point H (P.free i)
      (fun _ z m => acts i z (H.regular_at (P.free i) m)) fixed)
    ((lifts k).fixes_point H (P.free i) (fun h z m => e h z m i) fixed)
  exact fun i j z => (eq i z).trans (eq j z).symm

open Lean in
run_cmd do
  for name in [``same_lift, ``Bounds.separates, ``Lift.fixes_point,
      ``Lift.unique] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.TameLine
