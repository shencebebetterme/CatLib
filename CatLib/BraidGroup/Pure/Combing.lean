/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Combing/Basic.
-/
module

public import CatLib.BraidGroup.Pure.Action
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Group.Int.TypeTags

@[expose] public section
noncomputable section

/-!
# Combing of pure braids

This file has three parts: the homomorphism from the semidirect product of the free group on
`n` letters and the braid group on `n` strands onto the stabiliser of the last strand in the
braid group on `n + 1` strands; Artin's theorem that the action of the braid group on the free
group is faithful, with the injectivity of that homomorphism; and the resulting isomorphism
`CatLib.ArtinBraid.combing n` of the pure braid group on `n + 1` strands with the semidirect product of the
free group and the pure braid group on `n` strands.
-/

/-!
## The stabiliser of the last strand as a semidirect product

In the braid group on `n + 1` strands, conjugation of the pure braids `A_{k, n}` by the braids on
the first `n` strands is Artin's action on the letters `x_k`. Hence there is a homomorphism
`CatLib.ArtinBraid.Combing.stabHom n` from the semidirect product of the free group on `n` letters with the
braid group on `n` strands to the braid group on `n + 1` strands. Every braid on `n + 1` strands
is the product of a braid in its range and a descending product `σ (n - 1) ⋯ σ k`
(`CatLib.ArtinBraid.Combing.exists_stabHom_mul_descProd`), and the range is the subgroup of the braids whose
permutation fixes the last point (`CatLib.ArtinBraid.Combing.exists_stabHom_eq`).
-/

namespace CatLib.ArtinBraid

open GroupOn

namespace Combing

/-- The homomorphism from the free group on `n` letters to the braid group on `n + 1` strands
that sends the letter `x_k` to the pure braid `A_{k, n}`, in which the last strand makes a full
twist around the strand `k`. -/
def freeToBraid (n : ℕ) : FreeGroup (Fin n) →* GroupOn (n + 1) :=
  FreeGroup.lift fun k : Fin n => pureGen (adjacent (n + 1)) k.val (n - k.val - 1)

/-- The homomorphism `freeToBraid n` sends the letter `x_k` to the conjugate of `σ k ^ 2` by
`σ (n - 1) ⋯ σ (k + 1)`, that is, to the pure braid `A_{k, n}`. -/
@[simp]
theorem freeToBraid_of (n : ℕ) (k : Fin n) :
    freeToBraid n (FreeGroup.of k) = pureGen (adjacent (n + 1)) k.val (n - k.val - 1) := by
  simp [freeToBraid]

/-- The braid relation for the family of generators of `B_{n+1}`, with the bound `n`. -/
theorem gen_succ_braid (n : ℕ) (i : ℕ) (h : i + 1 < n) :
    adjacent (n + 1) i * adjacent (n + 1) (i + 1) * adjacent (n + 1) i =
      adjacent (n + 1) (i + 1) * adjacent (n + 1) i * adjacent (n + 1) (i + 1) :=
  adjacent_braid (n + 1) i (by omega)

/-- Conjugation of `A_{k, n}` by a generator of `B_n` is Artin's action on the letter `x_k`. -/
theorem gen_mul_freeToBraid_of {n : ℕ} (j : Fin (n - 1)) (k : Fin n) :
    adjacent (n + 1) j.val * freeToBraid n (FreeGroup.of k) * (adjacent (n + 1) j.val)⁻¹ =
      freeToBraid n (FreeGroup.artinInvHom (⟨j.val, by omega⟩ : Fin n) ⟨j.val + 1, by omega⟩ (FreeGroup.of k)) := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  have hc := adjacent_far (n + 1)
  have hb := gen_succ_braid n
  rw [freeToBraid_of]
  simp only
  rcases lt_trichotomy k j with h | rfl | h
  · rw [FreeGroup.artinInvHom_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
      (by simp only [ne_eq, Fin.mk.injEq]; omega), freeToBraid_of]
    have := commute_pureGen_mid (N := n) hc hb (k := k) (d := n - k - 1) (j := j) h
      (by omega) (by omega)
    rw [this.eq, mul_inv_cancel_right]
  · rw [FreeGroup.artinInvHom_of_left, freeToBraid_of]
    have := conj_pureGen_self (N := n) hc hb (k := k) (e := n - k - 2) (by omega)
    rw [show n - k - 2 + 1 = n - k - 1 by omega] at this
    rw [this]
    simp only
    rw [show n - (k + 1) - 1 = n - k - 2 by omega]
  · rcases Nat.lt_or_ge k (j + 2) with h2 | h2
    · obtain rfl : k = j + 1 := by omega
      rw [FreeGroup.artinInvHom_of_right (by simp only [ne_eq, Fin.mk.injEq]; omega), map_mul, map_mul, map_inv,
        freeToBraid_of, freeToBraid_of]
      simp only
      have := conj_pureGen_succ (N := n) hc hb (k := j) (e := n - j - 2) (by omega)
      rw [show n - j - 2 + 1 = n - j - 1 by omega] at this
      rw [show n - (j + 1) - 1 = n - j - 2 by omega]
      exact this
    · rw [FreeGroup.artinInvHom_of_ne (by simp only [ne_eq, Fin.mk.injEq]; omega)
        (by simp only [ne_eq, Fin.mk.injEq]; omega), freeToBraid_of]
      have := commute_pureGen_of_lt hc (j := j) (k := k) (by omega) (n - k - 1)
      rw [this.eq, mul_inv_cancel_right]

/-- Conjugation of the image of the free group by a generator of `B_n` is Artin's action. -/
theorem gen_mul_freeToBraid {n : ℕ} (j : Fin (n - 1)) (x : FreeGroup (Fin n)) :
    adjacent (n + 1) j.val * freeToBraid n x * (adjacent (n + 1) j.val)⁻¹ =
      freeToBraid n (artin n (σ j) x) := by
  have key : ((MulAut.conj (adjacent (n + 1) j.val)).toMonoidHom.comp (freeToBraid n)) =
      (freeToBraid n).comp (artin n (σ j)).toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, artin_σ_apply]
    exact gen_mul_freeToBraid_of j k
  have := DFunLike.congr_fun key x
  simpa [MulAut.conj_apply] using this

/-- Conjugation of the image of the free group by a braid on the first `n` strands is Artin's
action of that braid. -/
theorem inclSucc_mul_freeToBraid {n : ℕ} (β : GroupOn n) (x : FreeGroup (Fin n)) :
    inclSucc n β * freeToBraid n x * (inclSucc n β)⁻¹ = freeToBraid n (artin n β x) := by
  induction β using gen_induction generalizing x with
  | one => simp
  | mul_gen g i hi ih =>
    have h1 := gen_mul_freeToBraid (n := n) ⟨i, hi⟩ x
    simp only at h1
    rw [map_mul, map_mul, MulAut.mul_apply, ← ih, adjacent_of_lt hi,  ← h1,
      ← adjacent_of_lt hi, inclSucc_gen hi]
    group
  | mul_gen_inv g i hi ih =>
    have h1 := gen_mul_freeToBraid (n := n) ⟨i, hi⟩
      ((artin n (σ ⟨i, hi⟩))⁻¹ x)
    simp only at h1
    rw [MulAut.apply_inv_self] at h1
    rw [map_mul, map_mul, MulAut.mul_apply, ← ih, adjacent_of_lt hi, map_inv, map_inv,
      ← adjacent_of_lt hi, inclSucc_gen hi, ← h1, adjacent_of_lt hi]
    group

/-- The homomorphism from the semidirect product of the free group on `n` letters with the braid
group on `n` strands, for Artin's action, to the braid group on `n + 1` strands: a letter `x_k`
goes to the pure braid `A_{k, n}` and a braid to its image under the inclusion. -/
def stabHom (n : ℕ) : FreeGroup (Fin n) ⋊[artin n] GroupOn n →* GroupOn (n + 1) :=
  SemidirectProduct.lift (freeToBraid n) (inclSucc n) fun β => by
    refine MonoidHom.ext fun x => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact (inclSucc_mul_freeToBraid β x).symm

/-- On the free group the homomorphism `stabHom n` is `freeToBraid n`. -/
@[simp]
theorem stabHom_inl (n : ℕ) (x : FreeGroup (Fin n)) :
    stabHom n (SemidirectProduct.inl x) = freeToBraid n x :=
  SemidirectProduct.lift_inl _ _ _ x

/-- On the braid group on `n` strands the homomorphism `stabHom n` is the inclusion into the
braid group on `n + 1` strands. -/
@[simp]
theorem stabHom_inr (n : ℕ) (β : GroupOn n) :
    stabHom n (SemidirectProduct.inr β) = inclSucc n β :=
  SemidirectProduct.lift_inr _ _ _ β

/-- The homomorphism `stabHom n` sends a pair to the product of the images of its two
components. -/
theorem stabHom_apply (n : ℕ) (x : FreeGroup (Fin n) ⋊[artin n] GroupOn n) :
    stabHom n x = freeToBraid n x.left * inclSucc n x.right := by
  conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right x]
  rw [map_mul, stabHom_inl, stabHom_inr]

/-- Every braid on `n + 1` strands is the product of a braid in the range of `stabHom n` and a
descending product `σ (n - 1) ⋯ σ k`. -/
theorem exists_stabHom_mul_descProd (n : ℕ) (g : GroupOn (n + 1)) :
    ∃ (x : FreeGroup (Fin n) ⋊[artin n] GroupOn n) (k : ℕ), k ≤ n ∧
      g = stabHom n x * descProd (adjacent (n + 1)) k (n - k) := by
  have hc := adjacent_far (n + 1)
  have hb := gen_succ_braid n
  have step : ∀ (x z : FreeGroup (Fin n) ⋊[artin n] GroupOn n) (r y r' : GroupOn (n + 1)),
      r * y = stabHom n z * r' → stabHom n x * r * y = stabHom n (x * z) * r' := by
    intro x z r y r' h
    rw [map_mul, mul_assoc, h, mul_assoc]
  induction g using gen_induction with
  | one => exact ⟨1, n, le_rfl, by simp⟩
  | mul_gen g j hj ih =>
    obtain ⟨x, k, hk, rfl⟩ := ih
    have hj' : j < n := by omega
    rcases lt_trichotomy j k with h | rfl | h
    · rcases Nat.lt_or_ge (j + 1) k with h2 | h2
      · have hjn : j < n - 1 := by omega
        refine ⟨x * SemidirectProduct.inr (adjacent n j), k, hk, step _ _ _ _ _ ?_⟩
        rw [stabHom_inr, inclSucc_gen hjn]
        exact (commute_descProd_of_lt hc h2 (n - k)).eq.symm
      · obtain rfl : k = j + 1 := by omega
        refine ⟨x, j, by omega, ?_⟩
        rw [mul_assoc]
        congr 1
        rw [show n - j = (n - (j + 1)) + 1 by omega, descProd_succ']
    · refine ⟨x * SemidirectProduct.inl (FreeGroup.of ⟨j, hj'⟩), j + 1, by omega,
        step _ _ _ _ _ ?_⟩
      obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
      rw [stabHom_inl, freeToBraid_of]
      simp only [hd, show n - (j + 1) = d by omega, Nat.add_sub_cancel]
      exact descProd_succ_mul_gen _ j d
    · have hjn : j - 1 < n - 1 := by omega
      refine ⟨x * SemidirectProduct.inr (adjacent n (j - 1)), k, hk, step _ _ _ _ _ ?_⟩
      rw [stabHom_inr, inclSucc_gen hjn]
      have := descProd_mul_gen (N := n) hc hb (k := k) (d := n - k) (i := j - k - 1) (by omega)
        (by omega)
      rw [show k + (j - k - 1) + 1 = j by omega, show k + (j - k - 1) = j - 1 by omega] at this
      exact this
  | mul_gen_inv g j hj ih =>
    obtain ⟨x, k, hk, rfl⟩ := ih
    have hj' : j < n := by omega
    rcases lt_trichotomy j k with h | rfl | h
    · rcases Nat.lt_or_ge (j + 1) k with h2 | h2
      · have hjn : j < n - 1 := by omega
        refine ⟨x * SemidirectProduct.inr (adjacent n j)⁻¹, k, hk, step _ _ _ _ _ ?_⟩
        rw [stabHom_inr, map_inv, inclSucc_gen hjn]
        exact ((commute_descProd_of_lt hc h2 (n - k)).inv_left).eq.symm
      · obtain rfl : k = j + 1 := by omega
        refine ⟨x * SemidirectProduct.inl (FreeGroup.of ⟨j, hj'⟩)⁻¹, j, by omega,
          step _ _ _ _ _ ?_⟩
        obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
        rw [stabHom_inl, map_inv, freeToBraid_of]
        simp only [hd, show n - (j + 1) = d by omega, Nat.add_sub_cancel]
        exact descProd_mul_gen_inv _ j d
    · refine ⟨x, j + 1, by omega, ?_⟩
      rw [mul_assoc]
      congr 1
      rw [show n - j = (n - (j + 1)) + 1 by omega, descProd_succ', mul_inv_cancel_right]
    · have hjn : j - 1 < n - 1 := by omega
      refine ⟨x * SemidirectProduct.inr (adjacent n (j - 1))⁻¹, k, hk, step _ _ _ _ _ ?_⟩
      rw [stabHom_inr, map_inv, inclSucc_gen hjn]
      have := descProd_mul_gen (N := n) hc hb (k := k) (d := n - k) (i := j - k - 1) (by omega)
        (by omega)
      rw [show k + (j - k - 1) + 1 = j by omega, show k + (j - k - 1) = j - 1 by omega] at this
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← this, mul_inv_cancel_right]

/-- The permutation of the descending product `σ (k + d - 1) ⋯ σ k` sends `k` to `k + d`. -/
theorem endpointPerm_descProd {n k d : ℕ} (h : k + d < n) :
    endpointPerm n (descProd (adjacent n) k d) ⟨k, by omega⟩ = ⟨k + d, h⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [descProd_succ, map_mul, Equiv.Perm.mul_apply, ih (by omega),
      endpointPerm_gen (show k + d < n - 1 by omega), Equiv.swap_apply_left]
    rfl

/-- The image of the free group in `B_{n+1}` consists of pure braids. -/
theorem endpointPerm_freeToBraid (n : ℕ) (x : FreeGroup (Fin n)) :
    endpointPerm (n + 1) (freeToBraid n x) = 1 := by
  have h : (endpointPerm (n + 1)).comp (freeToBraid n) = 1 := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    rw [MonoidHom.comp_apply, freeToBraid_of,
      pureGen_gen_eq_A k.val (n - k.val - 1) (by have := k.isLt; omega), MonoidHom.one_apply]
    exact Pure.mem_iff.1 (Pure.A_mem _ _)
  exact DFunLike.congr_fun h x

/-- The permutation of a braid in the range of `stabHom n` fixes the last point. -/
theorem endpointPerm_stabHom_last (n : ℕ) (x : FreeGroup (Fin n) ⋊[artin n] GroupOn n) :
    endpointPerm (n + 1) (stabHom n x) (Fin.last n) = Fin.last n := by
  rw [stabHom_apply, map_mul, endpointPerm_freeToBraid, one_mul, endpointPerm_inclSucc_last]

/-- A braid on `n + 1` strands whose permutation fixes the last point lies in the range of
`stabHom n`. -/
theorem exists_stabHom_eq {n : ℕ} {g : GroupOn (n + 1)}
    (hg : endpointPerm (n + 1) g (Fin.last n) = Fin.last n) : ∃ x, stabHom n x = g := by
  obtain ⟨x, k, hk, rfl⟩ := exists_stabHom_mul_descProd n g
  have h1 : endpointPerm (n + 1) (descProd (adjacent (n + 1)) k (n - k)) ⟨k, by omega⟩ = Fin.last n := by
    rw [endpointPerm_descProd (by omega)]
    exact Fin.ext (by simp only [Fin.val_last]; omega)
  have h2 : endpointPerm (n + 1) (stabHom n x * descProd (adjacent (n + 1)) k (n - k)) ⟨k, by omega⟩ =
      Fin.last n := by
    rw [map_mul, Equiv.Perm.mul_apply, h1, endpointPerm_stabHom_last]
  have h3 : (⟨k, by omega⟩ : Fin (n + 1)) = Fin.last n :=
    (endpointPerm (n + 1) _).injective (h2.trans hg.symm)
  obtain rfl : k = n := by simpa [Fin.ext_iff] using h3
  exact ⟨x, by simp⟩

end Combing

end CatLib.ArtinBraid

/-!
## Artin's theorem and the injectivity of the semidirect decomposition

Artin's action of the braid group on the free group is faithful, the inclusion `B_n → B_{n+1}` is
injective, and the homomorphism `CatLib.ArtinBraid.Combing.stabHom n` from the semidirect product of the free
group on `n` letters with `B_n` to `B_{n+1}` is injective. The three facts are proved together,
by induction on `n`: a braid in the range of `stabHom n` acts on the last letter `x_n` by
conjugation with a word whose image modulo `x_n` determines the free factor.
-/

namespace CatLib.ArtinBraid

open GroupOn

namespace Combing

/-- Modulo the letter `x_m`, the pure braid `A_{k, m}` acts trivially on every letter. -/
theorem killHom_pureFun {k m : ℕ} (h : k < m) (i : ℕ) :
    killHom m (pureFun k m i) = killHom m (FreeGroup.of i) := by
  have hk : k ≠ m := by omega
  rcases lt_trichotomy i k with hi | rfl | hi
  · rw [pureFun_of_lt hi]
  · rw [pureFun_left]
    simp [killHom_of_ne hk]
  · rcases lt_trichotomy i m with hi2 | rfl | hi2
    · rw [pureFun_mid hi hi2]
      simp [killHom_of_ne hk]
    · rw [pureFun_right h]
      simp [killHom_of_ne hk]
    · rw [pureFun_of_gt h hi2]

/-- Modulo the last letter, the braids in the image of the free group act trivially. -/
theorem killHom_artinNat_freeToBraid (n : ℕ) (x : FreeGroup (Fin n)) (y : FreeGroup ℕ) :
    killHom n (artinNat (n + 1) (freeToBraid n x) y) = killHom n y := by
  induction x using FreeGroup.induction_on generalizing y with
  | one => simp
  | of k =>
    have hk := k.isLt
    have key : (killHom n).comp
        (artinNat (n + 1) (freeToBraid n (FreeGroup.of k))).toMonoidHom = killHom n := by
      refine FreeGroup.ext_hom _ _ fun i => ?_
      rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, freeToBraid_of,
        artinNat_pureGen (by omega), show k.val + (n - k.val - 1) + 1 = n by omega,
        killHom_pureFun hk]
    exact DFunLike.congr_fun key y
  | inv_of k ih =>
    have h1 := ih (artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹) y)
    rw [← MulAut.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      MulAut.one_apply] at h1
    exact h1.symm
  | mul a b ha hb =>
    rw [map_mul, map_mul, MulAut.mul_apply, ha, hb]

/-- A braid in the image of the free group maps the last letter `x_n` to a conjugate `w x_n w⁻¹`,
where the image of `w` modulo `x_n` is the inverse of the given element of the free group. -/
theorem exists_artinNat_freeToBraid (n : ℕ) (x : FreeGroup (Fin n)) :
    ∃ w, artinNat (n + 1) (freeToBraid n x) (FreeGroup.of n) = w * FreeGroup.of n * w⁻¹ ∧
      killHom n w = (FreeGroup.map Fin.val x)⁻¹ := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨1, by simp, by simp⟩
  | of k =>
    have hk := k.isLt
    refine ⟨(FreeGroup.of k.val * FreeGroup.of n)⁻¹, ?_, ?_⟩
    · rw [freeToBraid_of, artinNat_pureGen (by omega),
        show k.val + (n - k.val - 1) + 1 = n by omega, pureFun_right hk, inv_inv]
    · simp [killHom_of_ne (show k.val ≠ n by omega)]
  | inv_of k ih =>
    obtain ⟨w, hw, hk⟩ := ih
    refine ⟨artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹) w⁻¹, ?_, ?_⟩
    · have h1 := congrArg (artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹)) hw
      rw [← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
        MulAut.one_apply, map_mul, map_mul,
        map_inv (artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹)) w] at h1
      rw [map_inv (artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹)) w, inv_inv]
      generalize artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹) w = a at h1 ⊢
      generalize artinNat (n + 1) (freeToBraid n (FreeGroup.of k)⁻¹) (FreeGroup.of n) = b at h1 ⊢
      rw [h1]
      group
    · rw [killHom_artinNat_freeToBraid, map_inv, hk, map_inv]
  | mul a b ha hb =>
    obtain ⟨wa, hwa, hka⟩ := ha
    obtain ⟨wb, hwb, hkb⟩ := hb
    refine ⟨artinNat (n + 1) (freeToBraid n a) wb * wa, ?_, ?_⟩
    · rw [map_mul, map_mul, MulAut.mul_apply, hwb, map_mul, map_mul, hwa, map_inv]
      group
    · rw [map_mul, killHom_artinNat_freeToBraid, hka, hkb, map_mul, mul_inv_rev]

/-- An element of the free group whose braid fixes the last letter is trivial. -/
theorem eq_one_of_artinNat_freeToBraid_fix {n : ℕ} {x : FreeGroup (Fin n)}
    (h : artinNat (n + 1) (freeToBraid n x) (FreeGroup.of n) = FreeGroup.of n) : x = 1 := by
  obtain ⟨w, hw, hk⟩ := exists_artinNat_freeToBraid n x
  have h1 : w * FreeGroup.of n * w⁻¹ = 1 * FreeGroup.of n * 1⁻¹ := by
    rw [← hw, h]
    simp
  have h2 := killHom_eq_of_conj_eq h1
  rw [hk, map_one, inv_eq_one] at h2
  exact FreeGroup.map_injective Fin.val_injective (h2.trans (map_one _).symm)

/-- A braid maps every letter to a conjugate of the letter given by its permutation. -/
theorem exists_artinNat_of {n : ℕ} (β : GroupOn n) (k : Fin n) :
    ∃ w, artinNat n β (FreeGroup.of k.val) = w * FreeGroup.of (endpointPerm n β k).val * w⁻¹ := by
  induction β using gen_induction generalizing k with
  | one => exact ⟨1, by simp⟩
  | mul_gen g j hj ih =>
    obtain ⟨k, hk⟩ := k
    have hne : j ≠ j + 1 := by omega
    rw [map_mul, map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply, artinNat_gen hj,
      artinAut_inv_apply, endpointPerm_gen hj]
    simp only
    rcases lt_trichotomy k j with h | rfl | h
    · rw [FreeGroup.artinInvHom_of_ne (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne
        (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)]
      exact ih ⟨k, hk⟩
    · rw [FreeGroup.artinInvHom_of_left, Equiv.swap_apply_left]
      exact ih ⟨k + 1, by omega⟩
    · rcases Nat.lt_or_ge k (j + 2) with h2 | h2
      · obtain rfl : k = j + 1 := by omega
        rw [FreeGroup.artinInvHom_of_right hne, Equiv.swap_apply_right]
        obtain ⟨w, hw⟩ := ih ⟨j, by omega⟩
        refine ⟨(artinNat n g (FreeGroup.of (j + 1)))⁻¹ * w, ?_⟩
        simp only at hw
        rw [map_mul, map_mul, map_inv, hw]
        group
      · rw [FreeGroup.artinInvHom_of_ne (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne
          (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)]
        exact ih ⟨k, hk⟩
  | mul_gen_inv g j hj ih =>
    obtain ⟨k, hk⟩ := k
    have hne : j ≠ j + 1 := by omega
    rw [map_mul, map_mul, map_inv, map_inv, MulAut.mul_apply, Equiv.Perm.mul_apply,
      artinNat_gen hj, inv_inv, artinAut_apply, endpointPerm_gen hj, Equiv.swap_inv]
    simp only
    rcases lt_trichotomy k j with h | rfl | h
    · rw [FreeGroup.artinHom_of_ne (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne
        (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)]
      exact ih ⟨k, hk⟩
    · rw [FreeGroup.artinHom_of_left, Equiv.swap_apply_left]
      obtain ⟨w, hw⟩ := ih ⟨k + 1, by omega⟩
      refine ⟨artinNat n g (FreeGroup.of k) * w, ?_⟩
      simp only at hw
      rw [map_mul, map_mul, map_inv, hw]
      group
    · rcases Nat.lt_or_ge k (j + 2) with h2 | h2
      · obtain rfl : k = j + 1 := by omega
        rw [FreeGroup.artinHom_of_right hne, Equiv.swap_apply_right]
        exact ih ⟨j, by omega⟩
      · rw [FreeGroup.artinHom_of_ne (by omega) (by omega), Equiv.swap_apply_of_ne_of_ne
          (by simp only [ne_eq, Fin.mk.injEq]; omega) (by simp only [ne_eq, Fin.mk.injEq]; omega)]
        exact ih ⟨k, hk⟩

theorem artinNat_injective (n : ℕ) : Function.Injective (artinNat n) :=
  (artinAction_injective n).comp (mirror n).injective

/-- The inclusion `B_n → B_{n+1}` is injective. -/
theorem inclSucc_injective (n : ℕ) : Function.Injective (inclSucc n) := by
  intro a b h
  apply artinNat_injective n
  rw [← artinNat_inclSucc, ← artinNat_inclSucc n b, h]

/-- The homomorphism from the semidirect product of the free group with `B_n` to `B_{n+1}` is
injective. -/
theorem stabHom_injective (n : ℕ) : Function.Injective (stabHom n) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  rw [stabHom_apply] at hx
  have h1 : artinNat (n + 1) (freeToBraid n x.left) (FreeGroup.of n) = FreeGroup.of n := by
    have h2 := congrArg (fun g => artinNat (n + 1) g (FreeGroup.of n)) hx
    rwa [map_mul, MulAut.mul_apply, artinNat_inclSucc, artinNat_of_ge _ le_rfl, map_one,
      MulAut.one_apply] at h2
  have hleft := eq_one_of_artinNat_freeToBraid_fix h1
  rw [hleft, map_one, one_mul] at hx
  have hright : x.right = 1 := inclSucc_injective n (hx.trans (map_one _).symm)
  exact SemidirectProduct.ext hleft hright

end Combing

end CatLib.ArtinBraid

/-!
## Combing of pure braids

The pure braid group on `n + 1` strands is the semidirect product of the free group on `n`
letters and the pure braid group on `n` strands, which acts on the free group by Artin's action:
`CatLib.ArtinBraid.combing n`. The free factor is the subgroup of the pure braids in which only the last
strand moves; its free generators are the braids `A_{k, n}`. Iterating the decomposition writes
every pure braid uniquely as a product of elements of free groups: the combed form of the braid.

## Main definitions and results

* `CatLib.ArtinBraid.pureArtin n`: Artin's action of the pure braid group on the free group.
* `CatLib.ArtinBraid.pureArtin_conj`: a pure braid maps every letter to a conjugate of itself, so the
  semidirect product is almost direct.
* `CatLib.ArtinBraid.combing n`: the isomorphism `P_{n+1} ≃* F_n ⋊ P_n`.
* `CatLib.ArtinBraid.GroupOn.artin_injective`: Artin's theorem, in the version on `n` letters.
-/

namespace CatLib.ArtinBraid

open GroupOn Combing

/-- Artin's action of the pure braid group on `n` strands on the free group on `n` letters, the
restriction of `CatLib.ArtinBraid.GroupOn.artin`: the generator `σ i` of the braid group acts by
`x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}`. -/
def pureArtin (n : ℕ) : ↥((endpointPerm n).ker) →* MulAut (FreeGroup (Fin n)) :=
  (artin n).comp ((endpointPerm n).ker).subtype

/-- A pure braid acts on the free group as it does as a braid. -/
@[simp]
theorem pureArtin_apply (n : ℕ) (p : ↥((endpointPerm n).ker)) :
    pureArtin n p = artin n (p : GroupOn n) :=
  rfl

namespace Combing

/-- The retraction of the free group on the natural numbers onto the free group on the first `n`
letters that kills the other letters. -/
def truncHom (n : ℕ) : FreeGroup ℕ →* FreeGroup (Fin n) :=
  FreeGroup.lift fun k => if h : k < n then FreeGroup.of (⟨k, h⟩ : Fin n) else 1

/-- The retraction `truncHom n` is a left inverse of the inclusion of the free group on the
first `n` letters. -/
@[simp]
theorem truncHom_map_val (n : ℕ) (x : FreeGroup (Fin n)) :
    truncHom n (FreeGroup.map Fin.val x) = x := by
  have h : (truncHom n).comp (FreeGroup.map Fin.val) = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun k => ?_
    simp [truncHom]
  exact DFunLike.congr_fun h x

end Combing

/-- A pure braid maps every letter of the free group to a conjugate of that letter. Hence pure
braids act trivially on the abelianisation of the free group. -/
theorem pureArtin_conj {n : ℕ} (p : ↥((endpointPerm n).ker)) (i : Fin n) :
    ∃ w, pureArtin n p (FreeGroup.of i) = w * FreeGroup.of i * w⁻¹ := by
  obtain ⟨w, hw⟩ := exists_artinNat_of (p : GroupOn n) i
  rw [Pure.mem_iff.1 p.2, Equiv.Perm.one_apply] at hw
  refine ⟨truncHom n w, ?_⟩
  have h0 : FreeGroup.map Fin.val (artin n (p : GroupOn n) (FreeGroup.of i)) =
      artinNat n (p : GroupOn n) (FreeGroup.of i.val) := by
    rw [map_val_artin, FreeGroup.map.of]
  have h1 : artin n (p : GroupOn n) (FreeGroup.of i) =
      truncHom n (w * FreeGroup.of i.val * w⁻¹) := by
    rw [← hw, ← h0, truncHom_map_val]
  rw [pureArtin_apply, h1, map_mul, map_mul, map_inv]
  congr 2
  rw [← FreeGroup.map.of (f := Fin.val), truncHom_map_val]

namespace GroupOn

/-- **Artin's theorem**: the action of the braid group on `n` strands on the free group on `n`
letters is faithful. -/
theorem artin_injective (n : ℕ) : Function.Injective (artin n) := by
  exact (artinRepresentation_injective (exists_artinRepresentation n).choose_spec).comp
    (mirror n).injective

end GroupOn

namespace Combing

/-- The inclusion of the semidirect product with the pure braid group into the semidirect product
with the braid group. -/
def pureToStab (n : ℕ) :
    FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker) →*
      FreeGroup (Fin n) ⋊[artin n] GroupOn n :=
  SemidirectProduct.map (MonoidHom.id _) ((endpointPerm n).ker).subtype fun _ => rfl

/-- The inclusion `pureToStab n` does not change the free component. -/
@[simp]
theorem pureToStab_left (n : ℕ) (x : FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker)) :
    (pureToStab n x).left = x.left :=
  rfl

/-- The inclusion `pureToStab n` sends the pure braid component to the same braid. -/
@[simp]
theorem pureToStab_right (n : ℕ) (x : FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker)) :
    (pureToStab n x).right = (x.right : GroupOn n) :=
  rfl

/-- A braid on the first `n` strands of `n + 1` strands is pure if and only if it is pure as a
braid on `n` strands. -/
theorem inclSucc_mem_pure_iff {n : ℕ} (β : GroupOn n) :
    inclSucc n β ∈ (endpointPerm (n + 1)).ker ↔ β ∈ (endpointPerm n).ker := by
  exact ⟨Pure.mem_of_inclSucc_mem, Pure.inclSucc_mem⟩

/-- The image of the free group in `B_{n+1}` consists of pure braids. -/
theorem freeToBraid_mem (n : ℕ) (x : FreeGroup (Fin n)) :
    freeToBraid n x ∈ (endpointPerm (n + 1)).ker :=
  Pure.mem_iff.2 (endpointPerm_freeToBraid n x)

/-- The homomorphism from the semidirect product of the free group on `n` letters with the pure
braid group on `n` strands to the pure braid group on `n + 1` strands. -/
def pureStabHom (n : ℕ) :
    FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker) →* ↥((endpointPerm (n + 1)).ker) :=
  ((stabHom n).comp (pureToStab n)).codRestrict ((endpointPerm (n + 1)).ker) fun x => by
    rw [MonoidHom.comp_apply, stabHom_apply]
    exact mul_mem (freeToBraid_mem n _) ((inclSucc_mem_pure_iff _).2 (SetLike.coe_mem _))

/-- The homomorphism `pureStabHom n` sends a pair to the product of the image of its free
component and its pure braid with one straight strand added. -/
theorem pureStabHom_coe (n : ℕ) (x : FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker)) :
    (pureStabHom n x : GroupOn (n + 1)) =
      freeToBraid n x.left * inclSucc n (x.right : GroupOn n) := by
  simp [pureStabHom, stabHom_apply]

/-- The homomorphism `pureStabHom n` is bijective: every pure braid on `n + 1` strands is, in
exactly one way, the product of a braid in the free subgroup of the last strand and a pure braid
on the first `n` strands. -/
theorem pureStabHom_bijective (n : ℕ) : Function.Bijective (pureStabHom n) := by
  constructor
  · intro x y h
    have h1 : stabHom n (pureToStab n x) = stabHom n (pureToStab n y) :=
      congrArg Subtype.val h
    have h2 := stabHom_injective n h1
    have hl := congrArg SemidirectProduct.left h2
    have hr := congrArg SemidirectProduct.right h2
    rw [pureToStab_left, pureToStab_left] at hl
    rw [pureToStab_right, pureToStab_right] at hr
    exact SemidirectProduct.ext hl (Subtype.ext hr)
  · intro g
    obtain ⟨x, hx⟩ := exists_stabHom_eq (g := (g : GroupOn (n + 1)))
      (by rw [Pure.mem_iff.1 g.2]; rfl)
    have hr : x.right ∈ (endpointPerm n).ker := by
      rw [← inclSucc_mem_pure_iff]
      have h1 : inclSucc n x.right = (freeToBraid n x.left)⁻¹ * g := by
        rw [← hx, stabHom_apply, inv_mul_cancel_left]
      rw [h1]
      exact mul_mem (inv_mem (freeToBraid_mem n _)) g.2
    refine ⟨⟨x.left, ⟨x.right, hr⟩⟩, Subtype.ext ?_⟩
    rw [pureStabHom_coe, ← hx, stabHom_apply]

end Combing

/-- Combing: the pure braid group on `n + 1` strands is the semidirect product of the free group
on `n` letters and the pure braid group on `n` strands, for Artin's action. The inverse
isomorphism sends the letter `x_k` to the pure braid `A_{k, n}`, in which the last strand makes a
full twist around the strand `k`, and a pure braid on `n` strands to the same braid with one
straight strand added. -/
noncomputable def combing (n : ℕ) :
    ↥((endpointPerm (n + 1)).ker) ≃* FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker) :=
  (MulEquiv.ofBijective (pureStabHom n) (pureStabHom_bijective n)).symm

/-- The inverse of the combing sends a pair to the product of the image of its free component
and its pure braid with one straight strand added. -/
theorem combing_symm_apply (n : ℕ) (x : FreeGroup (Fin n) ⋊[pureArtin n] ↥((endpointPerm n).ker)) :
    ((combing n).symm x : GroupOn (n + 1)) =
      freeToBraid n x.left * inclSucc n (x.right : GroupOn n) :=
  pureStabHom_coe n x

/-- The inverse of combing on the free factor. -/
theorem combing_symm_inl (n : ℕ) (x : FreeGroup (Fin n)) :
    ((combing n).symm (SemidirectProduct.inl x) : GroupOn (n + 1)) = freeToBraid n x := by
  rw [combing_symm_apply]
  simp

/-- The inverse of combing sends the letter `x_k` to the pure braid `A_{k, n}`. -/
theorem combing_symm_inl_of (n : ℕ) (k : Fin n) :
    ((combing n).symm (SemidirectProduct.inl (FreeGroup.of k)) : GroupOn (n + 1)) =
      Pure.A k.castSucc (Fin.last n) := by
  have hk := k.isLt
  rw [combing_symm_inl, freeToBraid_of, pureGen_gen_eq_A k.val (n - k.val - 1) (by omega)]
  congr 1
  exact Fin.ext (by simp only [Fin.val_last]; omega)

/-- The inverse of combing sends a pure braid on `n` strands to the same braid with one straight
strand added. -/
theorem combing_symm_inr (n : ℕ) (p : ↥((endpointPerm n).ker)) :
    ((combing n).symm (SemidirectProduct.inr p) : GroupOn (n + 1)) =
      inclSucc n (p : GroupOn n) := by
  rw [combing_symm_apply]
  simp

/-- Every pure braid on `n + 1` strands is the product of a braid in the image of the free group
and a pure braid on the first `n` strands. -/
theorem eq_freeToBraid_mul_inclSucc {n : ℕ} (g : ↥((endpointPerm (n + 1)).ker)) :
    (g : GroupOn (n + 1)) = freeToBraid n (combing n g).left *
      inclSucc n ((combing n g).right : GroupOn n) := by
  have h := combing_symm_apply n (combing n g)
  rwa [MulEquiv.symm_apply_apply] at h

end CatLib.ArtinBraid
