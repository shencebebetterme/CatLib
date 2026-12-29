/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:00:03 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceTensor
public import CatLib.HopfAlgebra.Quantum.SL2.Tilting
public import CatLib.HopfAlgebra.Quantum.SL2.TensorNegligible
public import CatLib.HopfAlgebra.Quantum.SL2.WeylRelations

/-! # The quantum trace ideal on tilting modules

Ordinary quantum-group relations hold on the two generating words and
descend to all their retracts. Resolution through a Schur family suffices
to descend the original coproduct tensor product to the trace quotient.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open CategoryTheory MonoidalCategory Generators Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] {u : kˣ}

/-- The partial traces annihilate the radical on either side. -/
theorem Generators.Summand.tensorStable {G : Generators k} (hG : G.IsRepresentation)
    (hu : (G.u : k) ≠ (G.u : k)⁻¹) {L : Family k} (hs : L.IsSchur)
    (h : ∀ X : Summand G, Resolution L X.act 1) : TensorStable (Summand.qtrace G).relation := by
  apply CyclicTrace.tensorStable_of_radical
  · intro X Y Z f hf
    apply (Summand.radical_iff _ _ _).mpr
    exact ((Summand.radical_iff _ _ _).mp hf).tensorLeft f.property hs (h Y) (h Z)
      (Z.presentation.relations hG) (X.presentation.relations hG) hu
  · intro Y Z f X hf
    apply (Summand.radical_iff _ _ _).mpr
    exact ((Summand.radical_iff _ _ _).mp hf).tensorRight (u := G.u) f.property hs (h Y) (h Z) X.act

theorem standardAction_relations (hu : (u : k) ≠ (u : k)⁻¹) :
    Relations u (standardAction u) := by
  rw [← Weyl.act_one u hu]
  exact Weyl.relations _ _

theorem fundamental_isRepresentation (hu : (u : k) ≠ (u : k)⁻¹) :
    (fundamental u).IsRepresentation := by
  intro b
  change Bool at b
  cases b
  · change Relations u (trivial k).ops
    constructor <;> simp [trivial]
  · exact standardAction_relations hu

namespace Tilting

/-- Each tilting module has an actual action of the presented quantum group. -/
def representation (X : Tilting u) (hu : (u : k) ≠ (u : k)⁻¹) :
    QuantumSL2 u →ₐ[k] Matrix X.I X.I k :=
  Summand.representation X (fundamental_isRepresentation hu)

/-- With this instance the quotient tensor is the descent of the original
tensor product, and the projection is strong monoidal. -/
theorem tensorStable (hu : (u : k) ≠ (u : k)⁻¹) {L : Family k} (hs : L.IsSchur)
    (h : ∀ X : Tilting u, Resolution L X.act 1) : TensorStable (qtrace u).relation :=
  Summand.tensorStable (fundamental_isRepresentation hu) hu hs h

end Tilting
end CatLib.QuantumSL2
