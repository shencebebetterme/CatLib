/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:12:11 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularScale
public import CatLib.TensorCategory.RelativeSequence.Ordinary.HopfSequence
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-! # A counterexample to the printed scale in Proposition 2.10 -/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence.ScaleFailure
open CategoryTheory FiniteTensorCategory FiniteModuleRep
open Bialgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4200
set_option synthInstance.maxSize 4096
attribute [local instance] Standard.tensor
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]

/-- Start with the forgetful functor on representations, and use only
the unit subcategory of its kernel to act on vector spaces. -/
theorem of_hopf (H : Type u) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (h : Module.finrank k H ≠ 1) : ScaleFailure k (Module.finrank k H) := by
  let f := BialgHom.id k H
  let g := unitBialgHom k H
  let := restrictMonoidal k f
  let := restrictMonoidal k g
  let := Standard.tensor_restrict f
  let := Standard.tensor_restrict g
  have s := Standard.sequence f g (fun x => ⟨x,rfl⟩) (show Function.Injective g from
    Function.LeftInverse.injective (g := Coalgebra.counit (R := k)) (by intro z; simp [g]))
    (fun z => rfl) (by simp)
  have dim : globalFPDim k (FiniteModuleRep k H) = (Module.finrank k H : ℝ) := by
    rw [(FiniteModuleRep.isFiberFunctor k H).quasiFiberStructure.globalFPDim_eq_finrank_end,
      ← (FiniteModuleRep.endAlgEquivOfLarge k H).toLinearEquiv.finrank_eq]
  rw [← dim]
  apply of_ordinary k s
  rw [dim]
  exact_mod_cast h

/-- For the group algebra of the two-element group, the regular
coefficient is scaled by √2. The printed multiplier is 2. -/
theorem two : ScaleFailure k 2 := by
  let H := MonoidAlgebra k (Multiplicative (ZMod 2))
  have dim : Module.finrank k H = 2 := by
    rw [Module.finrank_eq_nat_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod 2)) k)]
    simp
  have h := of_hopf k H (by rw [dim]; decide)
  simpa [dim] using h

end CatLib.RelativeSequence.ScaleFailure
