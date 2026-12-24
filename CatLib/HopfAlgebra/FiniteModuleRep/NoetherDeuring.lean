/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 10:14:29 +08:00
-/
module

public import CatLib.LinearAlgebra.FiniteScalarDescent
public import CatLib.HopfAlgebra.FiniteModuleRep.CancelCopies

/-! # Noether–Deuring over an algebraic field extension

Finite-dimensional modules that become isomorphic after extension of
scalars are already isomorphic. No splitting hypothesis on the algebra
and no separability hypothesis on the extension are necessary.
-/

@[expose] public section
namespace CatLib.FiniteModuleRep
open scoped TensorProduct
open Module
set_option backward.isDefEq.respectTransparency false

variable {k K A M N : Type*} [Field k] [Field K] [Algebra k K] [Algebra.IsIntegral k K]
    [Ring A] [Algebra k A] [AddCommGroup M] [AddCommGroup N]
    [Module k M] [Module A M] [IsScalarTower k A M] [FiniteDimensional k M]
    [Module k N] [Module A N] [IsScalarTower k A N] [FiniteDimensional k N]

theorem noether_deuring (e : K ⊗[k] M ≃ₗ[K] K ⊗[k] N)
    (comm : ∀ (a : A) (x : K ⊗[k] M),
      e (((Algebra.lsmul k k M) a).lTensor K x) = ((Algebra.lsmul k k N) a).lTensor K (e x)) :
    Nonempty (M ≃ₗ[A] N) := by
  obtain ⟨d,hd,u,inj,h⟩ := FiniteScalarDescent.copies e.toLinearMap e.injective
  have dim := e.finrank_eq
  rw [finrank_baseChange,finrank_baseChange] at dim
  have eq : finrank k (Fin d → M) = finrank k (Fin d → N) := by
    simp only [finrank_pi_fintype,dim]
  let t := LinearEquiv.ofBijective u ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := u) eq).mp inj⟩
  apply cancel_copies k hd
  exact { t.toAddEquiv with
    map_smul' := fun a x => h ((Algebra.lsmul k k M) a) ((Algebra.lsmul k k N) a) (comm a) x }

end CatLib.FiniteModuleRep
