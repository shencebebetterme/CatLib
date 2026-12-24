/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:21:25 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.CancelCopies
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Descent of freeness from finite powers over augmented algebras

The one-dimensional representation counts the free summands. Its use is
essential since an indecomposable summand of a matrix algebra may have a
free direct power without being free itself.
-/

@[expose] public section
namespace CatLib.FiniteModuleRep
open Module
set_option backward.isDefEq.respectTransparency false
variable {k B M : Type*} [Field k] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module B M] [IsScalarTower k B M]
  [FiniteDimensional k M] [FiniteDimensional k B]

/-- If a positive finite power of M is free, M is free as well. -/
theorem free_of_copies (ε : B →ₐ[k] k) {d : ℕ} (hd : 0 < d)
    {I : Type*} [Fintype I] (e : (Fin d → M) ≃ₗ[B] (I → B)) :
    Module.Free B M := by
  classical
  let := Module.compHom k ε.toRingHom
  let : SMulCommClass B k k := ⟨fun b x y => mul_left_comm (ε b) x y⟩
  let c : ((Fin d → M) →ₗ[B] k) ≃ₗ[k] ((I → B) →ₗ[B] k) :=
    { e.arrowCongrAddEquiv (LinearEquiv.refl B k) with map_smul' := by intros; rfl }
  let l : (Fin d → (M →ₗ[B] k)) ≃ₗ[k] (I → k) :=
    ((LinearMap.lsum B (fun _ : Fin d => M) k).trans c).trans (LinearEquiv.piRing B k I k)
  let : FiniteDimensional k (M →ₗ[B] k) := by
    apply FiniteDimensional.of_injective (l.toLinearMap.comp
      (LinearMap.single (R := k) (φ := fun _ : Fin d => M →ₗ[B] k) ⟨0,hd⟩))
    intro x y eq
    have h := l.injective eq
    simpa using congrFun h (⟨0,hd⟩ : Fin d)
  let n := finrank k (M →ₗ[B] k)
  have card : Fintype.card I = Fintype.card (Σ _ : Fin d, Fin n) := by
    simpa [finrank_pi_fintype, n] using l.finrank_eq.symm
  let i := Fintype.equivOfCardEq card
  let p := (e.trans (LinearEquiv.piCongrLeft B (fun _ => B) i)).trans
    (LinearEquiv.piCurry B (fun (_ : Fin d) (_ : Fin n) => B))
  obtain ⟨q⟩ := cancel_copies k hd p
  exact Module.Free.of_equiv q.symm

end CatLib.FiniteModuleRep
