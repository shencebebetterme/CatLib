/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:31:38 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryThreeIndex
public import Mathlib.GroupTheory.Subgroup.Center
public import Mathlib.GroupTheory.QuotientGroup.Basic
import CatLib.GroupTheory.SolvableRadical

/-! # Solvable subgroup indices in central quotients of SU₃

When the index is coprime to the characteristic, the upper unipotent
subgroup fixes a coset. The opposite root subgroup then gives Q³ distinct
cosets. The proof works for every prime power Q ≥ 3.
-/

public section
namespace CatLib.Unitary

open Matrix Subgroup

variable {F : Type*} [Field F] [Finite F] [StarRing F] {Q : ℕ}

/-- Degree bound for every group containing a central quotient of the
isotropic model. -/
theorem Three.degree (hq : 3 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q) {S : Type*} [Group S] [Finite S]
    (f : Three.model F →* S) (cent : f.ker ≤ center (Three.model F))
    (J : Subgroup S) (sol : Group.IsSolvable J) (cop : Q.Coprime J.index) :
    Q^3 ≤ J.index := by
  let := Fintype.ofFinite F
  obtain ⟨p,_,n,hp,eq⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card,card] at eq
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp
    (show Q ∣ p^n.val by rw [← eq]; exact dvd_pow_self _ (by decide))
  have pg : IsPGroup p (Three.unipotent F) := by
    apply IsPGroup.of_card (n := i*3)
    rw [Three.unipotent_card (by omega) card frob,hi,pow_mul]
  have nd : ¬ p ∣ Nat.card (S ⧸ J) := hp.coprime_iff_not_dvd.mp
    ((cop.pow_left 2).of_dvd_left (by rw [eq]; exact dvd_pow_self _ n.ne_zero))
  let u := f.comp (inclusion Three.unipotent_le)
  let := MulAction.compHom (S ⧸ J) u
  obtain ⟨x,hx⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card (S ⧸ J) nd
  obtain ⟨y,rfl⟩ := QuotientGroup.mk_surjective x
  let g := (MulAut.conj y⁻¹).toMonoidHom.comp f
  have : Group.IsSolvable g.ker := by
    unfold g
    rw [MonoidHom.ker_comp_of_injective f _ (MulAut.conj y⁻¹).injective]
    exact Group.isSolvable_of_isSolvable_injective (inclusion_injective cent)
  have mem (a : Three.unipotent F) : inclusion Three.unipotent_le a ∈ J.comap g := by
    have mov : u a • (QuotientGroup.mk y : S ⧸ J) = QuotientGroup.mk y :=
      MulAction.mem_fixedPoints.mp hx a
    have h : y⁻¹ * (u a * y) ∈ J := QuotientGroup.eq.mp mov.symm
    change y⁻¹ * u a * (y⁻¹)⁻¹ ∈ J
    rwa [inv_inv,mul_assoc]
  apply (Three.index_of_upper hq card frob _ (solvable_comap g J) mem).trans
  rw [index_comap,← J.relIndex_top_right]
  exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)

variable (hq : 3 ≤ Q) (card : Nat.card F = Q^2) (star_pow : ∀ x : F, star x = x^Q)
  (N : Subgroup (specialUnitaryGroup (Fin 3) F)) [N.Normal]
  (cent : N ≤ center (specialUnitaryGroup (Fin 3) F))
  (J : Subgroup (specialUnitaryGroup (Fin 3) F ⧸ N))
  (sol : Group.IsSolvable J) (cop : Q.Coprime J.index)

include hq card star_pow cent sol cop

/-- Every solvable subgroup of a central quotient of SU₃ whose index
is prime to Q has index at least Q³. -/
theorem three_degree_cube : Q^3 ≤ J.index := by
  obtain ⟨f,inj⟩ := Three.exists_embedding (by omega) card star_pow
  refine Three.degree hq card star_pow ((QuotientGroup.mk' N).comp f) ?_ J sol cop
  rw [← MonoidHom.comap_ker,QuotientGroup.ker_mk']
  exact (comap_mono cent).trans (comap_center_le_center inj)

/-- The quadratic estimate used to exclude indices dividing Q²−Q+1. -/
theorem three_degree : Q^2 ≤ J.index :=
  (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 2 ≤ 3)).trans
    (three_degree_cube hq card star_pow N cent J sol cop)

end CatLib.Unitary
