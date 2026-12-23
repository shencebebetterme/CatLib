/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:22:23 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.DoubleCross
public import CatLib.HopfAlgebra.QuantumDouble.OppositeBidual
public import CatLib.HopfAlgebra.QuantumDouble.Retraction

/-! # Exact factorization of the representation category of the dual double -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble
open CategoryTheory FiniteModuleRep FiniteFactorization WithConv
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 16384
set_option maxRecDepth 4096
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)
local notation "B" => Presented k H
local notation "V" => WithConv (Module.Dual k (B))
local instance dualDoubleFiniteDualH : FiniteDimensional k (D) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
local instance dualDoubleFiniteDualDouble : FiniteDimensional k (V) :=
  Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k (B))).symm
local instance dualDoubleHopfD : HopfAlgebra k (D) := dualCopHopfAlgebra k H
local instance dualDoubleHopfV : HopfAlgebra k (V) := dualHopfAlgebra k (B)
local instance dualDoubleHopfBi : HopfAlgebra k (WithConv (Module.Dual k (D))) := dualHopfAlgebra k (D)
local instance dualDoubleHopfOp : HopfAlgebra k Hᵐᵒᵖ := MulOpposite.hopfAlgebra (finite_antipode_bijective k H)

/-- Inclusion of the first factor in the presented double. -/
def primalInclusion : H →ₐc[k] (B) :=
  (projection k H).comp (OrderedPresentation.inlBialgHom k H (D))

theorem primalInclusion_left (x : H) :
    primalInclusion k H x = OrderedPresentation.left (cross k H) x :=
  projection_apply k H _

theorem ordered_double :
    Function.Bijective (OrderedPresentation.ordered (primalInclusion k H).toAlgHom
      (dualInclusion k H).toAlgHom) := by
  have h : OrderedPresentation.ordered (primalInclusion k H).toAlgHom
      (dualInclusion k H).toAlgHom = (multiplicationEquiv k H).toLinearMap := by
    refine TensorProduct.ext' fun x p => ?_
    change primalInclusion k H x * dualInclusion k H p = multiplicationEquiv k H _
    rw [primalInclusion_left,dualInclusion_right,multiplicationEquiv_tmul]
  rw [h]
  exact (multiplicationEquiv k H).bijective

/-- Restrict to the dual factor of D(H) and undo the evaluation isomorphism. -/
def oppositeProjection : (V) →ₐc[k] Hᵐᵒᵖ :=
  (oppositeBidual k H).symm.toBialgHom.comp (transpose (dualInclusion k H))

/-- Restriction of functionals to the primal factor. The target carries
the ordinary convolution product. -/
def primalProjection :
    letI := dualHopfAlgebra k H
    (V) →ₐc[k] (D) := by
  let := dualHopfAlgebra k H
  exact transpose (primalInclusion k H)

/-- Basak–Gelaki, Example 4.5. The factors are Rep(Hᵒᵖ), then Rep(H*).
The double and both inclusions are the ones from the generator presentation. -/
theorem dual_double [IsAlgClosed k] :
    letI := finiteTensorCategory (finite_antipode_bijective k (V))
    letI := dualHopfAlgebra k H
    Exact (k:=k) (restrict k (oppositeProjection k H).toAlgHom)
      (restrict k (primalProjection k H).toAlgHom) :=
  reverse_double_cross (primalInclusion k H) (dualInclusion k H)
    (ordered_double k H) (oppositeBidual k H).symm

/-- The first arrow is inflation along the opposite projection.
The second is inflation along restriction to H in D(H). -/
def dualDoubleDiagram [IsAlgClosed k] :
    letI := dualHopfAlgebra k H
    letI := finiteTensorCategory (finite_antipode_bijective k Hᵐᵒᵖ)
    letI := finiteTensorCategory (finite_antipode_bijective k (D))
    Diagram k (FiniteModuleRep k (D)) (FiniteModuleRep k Hᵐᵒᵖ) := by
  obtain ⟨x,y⟩ := ordered_injections (primalInclusion k H) (dualInclusion k H)
    (ordered_double k H).1
  have ho := (oppositeBidual k H).symm.surjective.comp (transpose_onto (dualInclusion k H) y)
  have hp := transpose_onto (primalInclusion k H) x
  let := dualHopfAlgebra k H
  exact projectionDiagram (oppositeProjection k H) (primalProjection k H) ho hp (dual_double k H)

end CatLib.QuantumDouble
