/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:38:03 +08:00
-/
module

public import CatLib.Models.SlTwo.PieriComparison
public import CatLib.Models.SlTwo.ModuleGraphs
public import CatLib.Models.SlTwo.QuantumParameter
public import CatLib.Models.SlTwo.QuantumRigidity

/-! # Comparing the fundamental right tensor adjunctions

The spin-half object and the fundamental tilting module have the same
multiplicity graph and the same self-pairing loop. The Perron vector
is the dimension function of the recoupling category. Its eigenvalue
is below two, so the graph determines the adjunction, including its
counit, up to a label-preserving equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

namespace QuantumSL2.Weyl
open SlTwo

variable {ℓ : ℕ} {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2))
    [TensorStable (Tilting.qtrace q).relation] (pos : 0 < ℓ)
    (hq : (q : ℂ) = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)))

local notation "M" => SU2 ℓ
local notation "N" => Tilting.Quotient q
local notation "P" => Tilting.project q
local notation "D" => SU2.data ℓ
local notation "X" => RecouplingData.spinHalf (D) pos
local notation "Y" => CategoryTheory.Functor.obj (P) (Tilting.standard q)

include hq in
/-- The fundamental quotient loop in the normalization of the recoupling model. -/
theorem fundamentalPairing_loop_of_standard :
    letI := fundamentalPairing h pos
    η_ (Y) (Y) ≫ ε_ (Y) (Y) = -(fusionFPDim ℂ (X) : ℂ) • 𝟙 (𝟙_ N) := by
  rw [(D).spinHalf_dim pos, ← quantumInteger_two h hq]
  exact fundamentalPairing_loop h pos

include hq in
/-- At the standard root there is a linear equivalence carrying each
homogeneous line to the corresponding simple tilting module. The
intertwiner for right tensoring respects the two evaluation maps. -/
theorem equivalence_of_standard :
    letI := (D).spinHalfPairing pos
    letI := fundamentalPairing h pos
    ∃ E : M ≌ N, E.functor.Linear ℂ ∧
      (∀ i, Nonempty (E.functor.obj (SU2.line ℓ i) ≅ simpleObject h i)) ∧
      ∃ T : E.functor ⋙ tensorRight Y ≅ tensorRight X ⋙ E.functor, ∀ x,
        (tensorRight Y).map (T.hom.app x) ≫ T.hom.app ((tensorRight X).obj x) ≫
          E.functor.map ((tensorRightAdjunction X X).counit.app x) =
            (tensorRightAdjunction Y Y).counit.app (E.functor.obj x) := by
  let := (D).spinHalfPairing pos
  let := fundamentalPairing h pos
  let := fusionCategory h pos
  exact ((D).pieri pos).equivalence_of_loop (pieri h pos)
    ((D).spinHalf_loop pos) (fundamentalPairing_loop_of_standard h pos hq)

end QuantumSL2.Weyl
end CatLib
