/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:39:26 +08:00
-/
module

public import CatLib.FusionRing.BasisEmbedding

/-! # Recovering a based ring isomorphism from its coefficients

No finiteness assumption on the set of labels is needed. Each product
has a finite expansion in the integral basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData

variable {I J A R : Type*} [Ring A] [Ring R] (B : BasedRingData I A)

/-- Multiplicativity on basis pairs suffices even for a noncommutative target. -/
theorem map_mul_of_basis (f : A →+ R)
    (mul : ∀ i j, f (B.basis i * B.basis j) = f (B.basis i) * f (B.basis j)) (x y : A) :
    f (x * y) = f x * f y := by
  rw [← B.basis.linearCombination_repr x, ← B.basis.linearCombination_repr y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_sum, map_zsmul, mul]

variable (P : BasedRingData J R) (e : I ≃ J)
    (h : ∀ i j l, B.coeff i j l = P.coeff (e i) (e j) (e l))

/-- The integral linear map on the simple basis is multiplicative if the
labels identify the multiplication coefficients. -/
def ringEquivOfCoefficients : A ≃+* R := by
  let L := B.basis.equiv P.basis e
  have hb (i : I) : L (B.basis i) = P.basis (e i) := B.basis.equiv_apply i P.basis e
  have hc (l : I) : (P.basis.coord (e l)).comp L.toLinearMap = B.basis.coord l := by
    apply B.basis.ext
    intro i
    change P.basis.repr (L (B.basis i)) (e l) = B.basis.repr (B.basis i) l
    classical
    simp [hb, Finsupp.single_apply]
  refine { L.toAddEquiv with
    map_mul' := B.map_mul_of_basis L.toAddEquiv.toAddMonoidHom ?_ }
  intro i j
  change L (B.basis i * B.basis j) = L (B.basis i) * L (B.basis j)
  rw [hb, hb]
  apply P.basis.repr.injective
  ext l
  obtain ⟨m, rfl⟩ := e.surjective l
  exact (LinearMap.congr_fun (hc m) _).trans (h i j m)

@[simp] theorem ringEquivOfCoefficients_basis (i : I) :
    B.ringEquivOfCoefficients P e h (B.basis i) = P.basis (e i) :=
  B.basis.equiv_apply i P.basis e

end CatLib.BasedRingData
