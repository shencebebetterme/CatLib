/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:04:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TraceDetection

/-! # Retracts of tensor words in based quantum modules

The alphabet contains a distinguished tensor unit. This allows a word to
represent any tensor power, including the zeroth. A presentation gives
a finite resolution of the identity through such words before taking the
quantum trace quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open Matrix QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- A family used to generate a tensor category of based modules.
The unit and all its divided powers are specified in coordinates. -/
structure Generators (k : Type) [Field k] extends Family k where
  u : kˣ
  one : Label
  [unique : Unique (J one)]
  unit_ops : (act one).ops E = 0 ∧ (act one).ops F = 0 ∧
    (act one).ops K = 1 ∧ (act one).ops Kinv = 1
  unit_power : ∀ d n, (act one).t d n = if n = 0 then 1 else 0
  unit_weight : ∀ i, (act one).wt i = 0

attribute [instance] Generators.unique

namespace Generators

variable {k : Type} [Field k] (G : Generators k)

local notation "V" => G.act
local notation "T" => DividedOperators.tensor G.u

/-- Left-associated, nonempty tensor words. The unit represents an empty word. -/
inductive Word : {I : Type} → [Fintype I] → [DecidableEq I] → DividedOperators k I → Prop
  | single (a : G.Label) : Word (V a)
  | append {I : Type} [Fintype I] [DecidableEq I] {A : DividedOperators k I}
      (w : Word A) (b : G.Label) : Word (T A (V b))

/-- A retract of a finite direct sum of words. The matrices encode
the components of the inclusion and retraction. -/
structure Envelope {I : Type} [Fintype I] [DecidableEq I] (A : DividedOperators k I) where
  S : Type
  [finite : Fintype S]
  J : S → Type
  [finiteJ : ∀ s, Fintype (J s)]
  [eqJ : ∀ s, DecidableEq (J s)]
  moduleAt : ∀ s, DividedOperators k (J s)
  word : ∀ s, Word G (moduleAt s)
  i : ∀ s, Matrix I (J s) k
  p : ∀ s, Matrix (J s) I k
  incl : ∀ s, DividedIntertwines A (moduleAt s) (i s)
  proj : ∀ s, DividedIntertwines (moduleAt s) A (p s)
  total : ∑ s, i s * p s = 1

variable {G} {I : Type} [Fintype I] [DecidableEq I] {A : DividedOperators k I}

/-- To resolve every word, resolve the individual letters and the products
of the resolving objects with one letter on the right. -/
theorem Word.resolve (w : Word G A) {L : Family k}
    (base : ∀ b, Resolution L (G.act b) 1)
    (step : ∀ a b, Resolution L (T (L.act a) (G.act b)) 1) :
    Resolution L A 1 := by
  induction w with
  | single b => exact base b
  | append _ b ih => exact ih.append G.u (G.act b) (fun a => step a b)

theorem Envelope.resolve (D : Envelope G A) {L : Family k}
    (base : ∀ b, Resolution L (G.act b) 1)
    (step : ∀ a b, Resolution L (T (L.act a) (G.act b)) 1) :
    Resolution L A 1 := by
  let := D.finite
  let := D.finiteJ
  let := D.eqJ
  rw [← D.total]
  classical
  generalize (Finset.univ : Finset D.S) = s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact .discard (fun _ _ => by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have e := ((D.word i).resolve base step).through (D.incl i) (D.proj i)
    rw [Matrix.mul_one] at e
    exact e.add ih

end Generators
end CatLib.QuantumSL2
