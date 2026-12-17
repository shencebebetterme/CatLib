/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:47:25 +08:00
-/
module

public import CatLib.FusionRing.PositiveBasis

/-! # Ring maps preserving the distinguished basis

An injection `e` of basis labels compatible with a unital ring homomorphism
preserves coordinates on its image. Hence it preserves the unit-support
functional `τ` and the duality determined by `τ(xᵢ xⱼ) = δᵢ,ⱼ*`.
-/

@[expose] public section
namespace CatLib
open scoped Classical

variable {ι κ A D : Type*} [Ring A] [Ring D]

section Positive
variable (B : PositiveBasis ι A) (P : PositiveBasis κ D)
    (f : A →+* D) (e : ι ↪ κ) (onBasis : ∀ i, f (B.basis i) = P.basis (e i))

include onBasis

/-- A basis-preserving embedding keeps the coefficient of `xᵢ` at label `e i`. -/
theorem PositiveBasis.repr_embedding (a : A) (i : ι) :
    P.basis.repr (f a) (e i) = B.basis.repr a i := by
  have eq : (P.basis.coord (e i)).comp f.toAddMonoidHom.toIntLinearMap = B.basis.coord i := by
    apply B.basis.ext
    intro j
    change P.basis.repr (f (B.basis j)) (e i) = B.basis.repr (B.basis j) i
    simp [onBasis,Finsupp.single_apply,e.injective.eq_iff]
  exact LinearMap.congr_fun eq a

/-- The unit-support trace is preserved, `τ(f a) = τ(a)`. -/
theorem PositiveBasis.tau_embedding (a : A) : P.tau (f a) = B.tau a := by
  have coords (i : ι) : P.basis.repr 1 (e i) = B.basis.repr 1 i := by
    simpa only [map_one] using B.repr_embedding P f e onBasis 1 i
  have eq : P.tau.comp f.toAddMonoidHom.toIntLinearMap = B.tau := by
    apply B.basis.ext
    intro i
    change P.tau (f (B.basis i)) = B.tau (B.basis i)
    rw [onBasis,P.tau_basis,B.tau_basis,coords]
  exact LinearMap.congr_fun eq a
end Positive

/-- The dual label satisfies `e (i*) = (e i)*` for every basis-preserving embedding. -/
theorem BasedRingData.dual_embedding (B : BasedRingData ι A) (P : BasedRingData κ D)
    (f : A →+* D) (e : ι ↪ κ) (onBasis : ∀ i, f (B.basis i) = P.basis (e i)) (i : ι) :
    e (B.dual i) = P.dual (e i) := by
  have h := B.toPositiveBasis.tau_embedding P.toPositiveBasis f e onBasis
    (B.basis (B.dual i) * B.basis i)
  rw [map_mul,onBasis,onBasis,P.tau_mul,B.tau_mul,ite_eq_left rfl] at h
  by_contra neq
  simp [neq] at h

end CatLib
