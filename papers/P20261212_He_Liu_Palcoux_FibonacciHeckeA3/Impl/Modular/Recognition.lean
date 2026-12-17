/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Difference
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Middle
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Rational

/-! # Recovering the seven columns used in the Morita classification

For centers of rank-seven and rank-twenty-four fusion categories,
the normalized vacuum column and twists suffice. In comparison with
S. Palcoux, *Noncommutative Grothendieck rings of complex fusion
categories: rank 7*, Theorems 9.2 and 9.3, the argument only recovers
the columns at twist-one labels. It uses the induced unit in the base
category and two averaged moments to distinguish the last two columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
attribute [local instance] centerRigid fusionCategory_center

namespace HeckeSpectrum

variable {D : Type*} [Category* D] [FusionCategory ℂ D]
    (h : HeckeSpectrum D) (rank : Nat.card (SimpleClass D) = 24 ∨ Nat.card (SimpleClass D) = 7)

include rank in
/-- At either base rank the entire twist-one sector of the matrix
is fixed by the vacuum column and the twist spectrum. -/
theorem entries (i : Fin 29) (j : Fin 7) :
    60 * sphericalS h.p h.spherical (h.e i) (h.e (twistOne j)) = scaledS i j := by
  let a := h.datum
  have h1 := a.column1
  have h2 := a.column2 h1
  have h4 := a.column4 h1 h2
  obtain ⟨h3,pair⟩ := h.middle rank h1 h2 h4
  obtain ⟨h5,h6⟩ := a.last_columns pair (a.difference h2 h3 h4 pair)
  suffices a.Column j from this i
  fin_cases j
  · exact a.column0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6

include rank in
/-- The categorical center hypothesis of the classification from a
single column of `S` and the twists. -/
def toCenter : HeckeCenter D where
  p := h.p
  spherical := h.spherical
  e := h.e
  unit := h.unit
  z := h.z
  prim := h.prim
  emb := h.emb
  entries := h.entries rank
  twists := h.twists

end HeckeSpectrum
end CatLib.MoritaClassification
