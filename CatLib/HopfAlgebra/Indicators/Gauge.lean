/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 13:51:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.Twist
public import CatLib.HopfAlgebra.FiniteModuleRep.TwistPullback
public import CatLib.HopfAlgebra.Transport

/-! # The higher indicators are invariant under tensor equivalence of representation categories -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open Coalgebra WithConv HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
local notation "T₂" => H ⊗[k] H
local notation "Δ" => Bialgebra.comulAlgHom k H

variable {A : Type u} [Ring A] [HopfAlgebra k A]

theorem power_map (f : H →ₐc[k] A) (n : ℕ) (x : H) :
    power k A n (f x) = f (power k H n x) := by
  let pre := f.toCoalgHom.convPrecomp (A := A)
  let post := f.toAlgHom.convPostcomp (C := H)
  have h : pre ((toConv LinearMap.id)^n) = post ((toConv LinearMap.id)^n) := by
    rw [map_pow,map_pow]
    rfl
  exact congrArg (fun g => g.ofConv x) h

theorem traceIndicator_equiv (e : H ≃ₐc[k] A) (n : ℕ) :
    traceIndicator k H n = traceIndicator k A n := by
  unfold traceIndicator
  rw [← LinearMap.trace_conj' (antipode k ∘ₗ power k H n) e.toAlgEquiv.toLinearEquiv]
  apply congrArg (LinearMap.trace k A)
  ext x
  change e (antipode k (power k H n (e.symm x))) = antipode k (power k A n x)
  rw [← antipode_bialgEquiv]
  have h : power k A n (e (e.symm x)) = e (power k H n (e.symm x)) :=
    power_map e.toBialgHom n (e.symm x)
  rw [← h, BialgEquiv.apply_symm_apply]

variable [FiniteDimensional k H] [FiniteDimensional k A]
open CategoryTheory FiniteModuleRep

/-- Kashina–Montgomery–Ng, Theorem 2.2, and Shimizu, Corollary 6.4.
The tensor equivalence need not be given over the forgetful functors. -/
theorem gauge (E : FiniteModuleRep k A ≌ FiniteModuleRep k H)
    [E.functor.Monoidal] [E.functor.Linear k] (n : ℕ) :
    traceIndicator k A n = traceIndicator k H n := by
  let P : FiberFunctor k (FiniteModuleRep k A) := {
    F := E.functor ⋙ forget k H
    fiber := ⟨inferInstance, inferInstance, inferInstance, inferInstance, fun X =>
      (isFiberFunctor k H).finite (E.functor.obj X)⟩ }
  obtain ⟨J, i, hi⟩ := BialgebraTwist.exists_fiber P
  let := TwistedBy.hopfAlgebra J.property
  let : FiniteDimensional k (TwistedBy J.val) := inferInstanceAs (FiniteDimensional k A)
  let j : J.fiber.F ≅ E.functor ⋙ forget k H := i.symm
  let : j.hom.IsMonoidal := inferInstanceAs i.inv.IsMonoidal
  exact (twist J.property n).symm.trans (traceIndicator_equiv (J.pullback E j) n).symm

end CatLib.HopfIndicator
