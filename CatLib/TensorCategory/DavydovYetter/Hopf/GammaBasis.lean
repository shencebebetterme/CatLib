/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:56:52 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Gamma

/-! # The reversed dual basis in FGS (71)
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
local notation "A" => ReverseDual k H
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
attribute [local instance] CatLib.Bar.monadAdditive CatLib.Bar.monadLinear

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι k H) (W : ModuleCat.{u} k)

/-- Repeated summation in (71). Each dual factor is placed at the
right end, in reverse order to the output vector factors. -/
def expandBasis : (n : ℕ) → ((Fin n → A) → W) → tensorPower H n W
  | 0, f => f Fin.elim0
  | n+1, f => ∑ i, (show tensorPower H (n+1) W from
      b i ⊗ₜ[k] expandBasis n (fun w => f (Fin.snoc w (toConv (b.coord i)))))

def basisTensor : (n : ℕ) → (Fin n → ι) → W → tensorPower H n W
  | 0, _, y => y
  | n+1, u, y => b (u 0) ⊗ₜ[k] basisTensor n (u ∘ Fin.succ) y

def dualReverse (n : ℕ) (u : Fin n → ι) (i : Fin n) : A :=
  toConv (b.coord (u (Fin.rev i)))

omit [FiniteDimensional k H] [Fintype ι] in
theorem dualReverse_cons (n : ℕ) (i : ι) (u : Fin n → ι) :
    dualReverse k H b (n+1) (Fin.cons i u) =
      Fin.snoc (dualReverse k H b n u) (toConv (b.coord i)) := by
  funext j
  cases j using Fin.lastCases with
  | last => rw [Fin.snoc_last, dualReverse, Fin.rev_last, Fin.cons_zero]
  | cast j => rw [Fin.snoc_castSucc, dualReverse, Fin.rev_castSucc, Fin.cons_succ]; rfl

omit [FiniteDimensional k H] in
theorem expandBasis_sum (n : ℕ) (f : (Fin n → A) → W) :
    expandBasis k H b W n f =
      ∑ u : Fin n → ι, basisTensor k H b W n u (f (dualReverse k H b n u)) := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ι)), Fintype.sum_prod_type]
    rw [expandBasis]
    refine Finset.sum_congr rfl fun i _ => ?_
    change b i ⊗ₜ[k] expandBasis k H b W n _ =
      ∑ u : Fin n → ι, (show H ⊗[k] tensorPower H n W from
        basisTensor k H b W (n+1) (Fin.cons i u) (f (dualReverse k H b (n+1) (Fin.cons i u))))
    rw [ih, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [dualReverse_cons]
    simp only [basisTensor, Fin.cons_zero, Function.comp_def, Fin.cons_succ]

end CatLib.DavydovYetter.Hopf
