/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:09:58 +08:00
-/
module

public import CatLib.HopfAlgebra.GroupLikeOrder
public import CatLib.HopfAlgebra.IntegralPairingTrace
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Linear algebra for Hopf algebras of prime dimension

A nontrivial group-like in a prime-dimensional Hopf algebra gives a whole
group algebra. The other ingredients are the two-dimensional case and the
parity obstruction to a traceless involution.
-/

@[expose] public section
noncomputable section
namespace CatLib.PrimeDimension
open LinearMap Module Coalgebra HopfAlgebra WithConv MonoidAlgebra
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

theorem card_groupLike_eq_finrank (hp : (finrank k H).Prime) [Nontrivial (GroupLike k H)] :
    Nat.card (GroupLike k H) = finrank k H := by
  let := finite_groupLike k H
  exact (hp.eq_one_or_self_of_dvd _ (card_groupLike_dvd_finrank k H)).resolve_left
    (Nat.ne_of_gt Finite.one_lt_card)

theorem isCyclic_groupLike (hp : (finrank k H).Prime) [Nontrivial (GroupLike k H)] :
    IsCyclic (GroupLike k H) := by
  let : Fact (finrank k H).Prime := ⟨hp⟩
  exact isCyclic_of_prime_card (card_groupLike_eq_finrank k H hp)

/-- The canonical map from the group algebra is a bialgebra isomorphism.
Its basis is the group of group-like elements, which is cyclic of prime order. -/
def groupAlgebraEquiv (hp : (finrank k H).Prime) [Nontrivial (GroupLike k H)] :
    MonoidAlgebra k (GroupLike k H) ≃ₐc[k] H := by
  let := finite_groupLike k H
  let f := liftGroupLikeBialgHom (R := k) (A := H)
  have dim : finrank k (MonoidAlgebra k (GroupLike k H)) = finrank k H :=
    (finrank_eq_nat_card_basis (MonoidAlgebra.basis _ k)).trans (card_groupLike_eq_finrank k H hp)
  have inj := liftGroupLikeBialgHom_injective k H
  exact BialgEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp inj⟩

theorem groupAlgebraEquiv_basis (hp : (finrank k H).Prime) [Nontrivial (GroupLike k H)]
    (g : GroupLike k H) :
    groupAlgebraEquiv k H hp (MonoidAlgebra.basis _ k g) = g.val :=
  liftGroupLikeBialgHom_basis k H g

/-- Every two-dimensional augmented algebra is commutative. -/
theorem commute_of_finrank_two {A : Type*} [Ring A] [Algebra k A] [FiniteDimensional k A]
    (aug : A →ₐ[k] k) (dim : finrank k A = 2) (x y : A) : Commute x y := by
  have onto : Function.Surjective aug.toLinearMap := fun c => ⟨algebraMap k A c, aug.commutes c⟩
  have rank := aug.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_self,dim] at rank
  let part (z : A) : LinearMap.ker aug.toLinearMap :=
    ⟨z - algebraMap k A (aug z), by simp⟩
  have split (z : A) : algebraMap k A (aug z) + (part z).val = z := by simp [part]
  have cm : Commute (part x).val (part y).val := by
    by_cases hx : part x = 0
    · rw [hx]; exact Commute.zero_left _
    · obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one (by omega : finrank k (LinearMap.ker aug.toLinearMap) = 1) hx (part y)
      rw [← hc]
      exact (Commute.refl _).smul_right c
  rw [← split x, ← split y]
  apply Commute.add_left
  · exact Algebra.commutes _ _
  · exact Commute.add_right (Commute.symm (Algebra.commutes _ _)) cm

omit [FiniteDimensional k H] in
/-- If multiplication is commutative, the antipode and its square give
successive convolution inverses of the identity and the antipode. -/
theorem antipode_sq_of_commute (comm : ∀ x y : H, Commute x y) : antipode k (A := H) ^ 2 = 1 := by
  let s := AlgHom.ofLinearMap (antipode k (A := H)) antipode_one
    (fun x y => (antipode_mul_antidistrib x y).trans (comm _ _).eq)
  have h := congrArg (s.convPostcomp (C := H)) (LinearMap.id_mul_antipode (R := k) (C := H))
  rw [map_mul, map_one] at h
  exact congrArg ofConv (left_inv_eq_right_inv LinearMap.id_mul_antipode h).symm

/-- An involution of an odd-dimensional space over a characteristic-zero
field has nonzero trace. Its negative eigenspace contributes twice its rank
to the difference between the dimension and the trace. -/
theorem trace_ne_zero_of_involution {V : Type*} [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [CharZero k] (T : Module.End k V)
    (sq : T ^ 2 = 1) (odd : Odd (finrank k V)) : LinearMap.trace k V T ≠ 0 := by
  intro tr
  let P := (2 : k)⁻¹ • (1 - T)
  have eq : (1 - T) * (1 - T) = (2 : k) • (1 - T) := by
    rw [sub_mul,mul_sub,one_mul,one_mul,mul_sub,mul_one,← pow_two,sq,two_smul]
    abel
  have idem : IsIdempotentElem P := by
    change ((2 : k)⁻¹ • (1 - T)) * ((2 : k)⁻¹ • (1 - T)) = _
    rw [smul_mul_assoc,mul_smul_comm,eq,smul_smul,smul_smul,mul_assoc,
      inv_mul_cancel₀ (two_ne_zero : (2:k) ≠ 0),mul_one]
  have h := idem.isProj_range.trace
  change LinearMap.trace k V ((2 : k)⁻¹ • (1 - T)) = _ at h
  simp only [map_smul,map_sub,LinearMap.trace_one,tr,sub_zero,smul_eq_mul] at h
  have e : (finrank k V : k) = 2 * (finrank k (LinearMap.range P) : k) := by
    linear_combination 2 * h
  have n : finrank k V = 2 * finrank k (LinearMap.range P) := by exact_mod_cast e
  obtain ⟨m,hm⟩ := odd
  omega

end CatLib.PrimeDimension

