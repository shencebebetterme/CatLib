/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:57 +08:00
-/
module

public import CatLib.BraidGroup.Hecke.Tower

/-! # Rescaling the Hecke generators

Scaling each generator by a unit scales the two parameters of the
quadratic relation in degrees one and two respectively. -/

@[expose] public section
noncomputable section
namespace CatLib.HeckeAlgebra
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [CommRing k] {a b a' b' : k} {n : ℕ}

/-- Send the generators of one normalization to scalar multiples of the
generators of the other. -/
def rescaleHom (s : k) (ha : a' = s * a) (hb : b' = s * s * b) :
    HeckeAlgebra k a' b' n →ₐ[k] HeckeAlgebra k a b n :=
  lift a' b' (fun i => s • T a b i) (fun i => by
    rw [smul_mul_assoc, mul_smul_comm, T_mul_self, smul_add, smul_add, ha, hb]
    simp only [Algebra.algebraMap_eq_smul_one, smul_smul, mul_assoc, mul_comm a s])
    (fun i j h => by simp only [smul_mul_assoc, mul_smul_comm, T_braid a b i j h])
    (fun i j h => by simp only [smul_mul_assoc, mul_smul_comm, T_comm a b i j h])

@[simp] theorem rescaleHom_T (s : k) (ha : a' = s * a) (hb : b' = s * s * b)
    (i : Fin (n-1)) : rescaleHom s ha hb (T a' b' i) = s • T a b i :=
  lift_T _ _ _ _ _ _ i

/-- The change of parameters is reversible for an invertible scalar. -/
def rescale (s : kˣ) (ha : a' = (s:k) * a) (hb : b' = (s:k) * s * b) :
    HeckeAlgebra k a' b' n ≃ₐ[k] HeckeAlgebra k a b n :=
  AlgEquiv.ofAlgHom (rescaleHom (s:k) ha hb)
    (rescaleHom ((s⁻¹:kˣ):k) (by rw [ha, ← mul_assoc, Units.inv_mul, one_mul])
      (by rw [hb, ← mul_assoc, mul_mul_mul_comm, Units.inv_mul, one_mul, one_mul]))
    (algHom_ext a b fun i => by
      simp only [AlgHom.comp_apply, map_smul, rescaleHom_T, smul_smul, Units.inv_mul,
        one_smul, AlgHom.id_apply])
    (algHom_ext a' b' fun i => by
      simp only [AlgHom.comp_apply, map_smul, rescaleHom_T, smul_smul, Units.mul_inv,
        one_smul, AlgHom.id_apply])

@[simp] theorem rescale_T (s : kˣ) (ha : a' = (s:k) * a) (hb : b' = (s:k) * s * b)
    (i : Fin (n-1)) : rescale s ha hb (T a' b' i) = (s:k) • T a b i :=
  rescaleHom_T _ _ _ _

/-- Jimbo's normalization has constant term one. The usual seminormal
parameter is the square of the eigenvalue on symmetric tensors. -/
def jimboEquiv (q : kˣ) (n : ℕ) :
    HeckeAlgebra k ((q:k) * q - 1) ((q:k) * q) n ≃ₐ[k]
      HeckeAlgebra k ((q:k) - ((q⁻¹:kˣ):k)) 1 n :=
  rescale q (by rw [mul_sub, Units.mul_inv]) (by rw [mul_one])

@[simp] theorem jimboEquiv_T (q : kˣ) (i : Fin (n-1)) :
    jimboEquiv q n (T ((q:k) * q - 1) ((q:k) * q) i) =
      (q:k) • T ((q:k) - ((q⁻¹:kˣ):k)) 1 i :=
  rescale_T _ _ _ _

end CatLib.HeckeAlgebra
