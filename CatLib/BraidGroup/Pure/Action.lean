/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Braid/Combing/Artin.
-/
module

public import CatLib.BraidGroup.ArtinRepresentation
public import CatLib.BraidGroup.Mirror
public import CatLib.BraidGroup.Pure.Basic
public import CatLib.BraidGroup.Garside.Invariants
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public section
noncomputable section

/-!
# Artin's action of the braid group on the free group

This file has five parts: word identities for elements of a group that satisfy the braid
relations, the Artin automorphisms of a free group with a criterion for the equality of
conjugates of a letter, the Artin generators as a family indexed by the natural numbers, Artin's
action of the braid group on `n` strands on the free group on `n` letters, and the values of
this action on the pure braids `A_{k, m}`.
-/

/-!
## Word identities for braid generators

Let `t 0, t 1, …` be elements of a group such that `t i` and `t j` commute for `i + 2 ≤ j` and
`t i`, `t (i + 1)` satisfy the braid relation for `i + 1 < N`. This part proves the identities
between the descending products `t (k + d - 1) ⋯ t k` and the conjugates
`pureGen t k d = (t (k + d) ⋯ t (k + 1)) (t k)² (t (k + d) ⋯ t (k + 1))⁻¹` that are used to comb
pure braids: in the braid group, `pureGen t k d` is the pure braid generator `A_{k, k + d + 1}`.
-/

namespace CatLib.ArtinBraid

namespace Combing

variable {G : Type*} [Group G]

variable (t : ℕ → G)

/-- The interval of `d` generators beginning at `k`, read in reverse. -/
abbrev descProd (k d : ℕ) := Garside.descProd (Garside.shiftFamily k t) d

/-- A two-strand twist in a family of Artin generators. -/
def pureGen (k d : ℕ) := Garside.band t k (d + 1) ^ 2

@[simp] theorem descProd_zero (k : ℕ) : descProd t k 0 = 1 := rfl

theorem descProd_succ (k d : ℕ) : descProd t k (d + 1) = t (k + d) * descProd t k d := rfl

@[simp] theorem pureGen_zero (k : ℕ) : pureGen t k 0 = t k * t k := by
  rw [pureGen, Garside.band_one, pow_two]

theorem pureGen_succ (k d : ℕ) :
    pureGen t k (d + 1) = t (k + d + 1) * pureGen t k d * (t (k + d + 1))⁻¹ := by
  rw [pureGen, pureGen, Garside.band_succ, conj_pow]
  rfl

theorem descProd_succ' (k d : ℕ) : descProd t k (d + 1) = descProd t (k + 1) d * t k := by
  rw [descProd, Garside.descProd_succ_eq, Garside.shift_shift]
  simp [descProd]

theorem pureGen_eq (k d : ℕ) :
    pureGen t k d = descProd t (k + 1) d * (t k * t k) * (descProd t (k + 1) d)⁻¹ := by
  rw [pureGen, Garside.band_succ_eq, conj_pow, pow_two]

theorem descProd_succ_mul_gen (k d : ℕ) :
    descProd t k (d + 1) * t k = pureGen t k d * descProd t (k + 1) d := by
  rw [descProd_succ', pureGen_eq]
  group

/-- A descending product times the inverse of the next generator, in terms of `pureGen`. -/
theorem descProd_mul_gen_inv (k d : ℕ) :
    descProd t (k + 1) d * (t k)⁻¹ = (pureGen t k d)⁻¹ * descProd t k (d + 1) := by
  rw [descProd_succ', pureGen_eq]
  group

variable {t}

section

variable (hc : ∀ i j, i + 2 ≤ j → Commute (t i) (t j))
include hc

/-- A generator commutes with a descending product of generators of much larger index. -/
theorem commute_descProd_of_lt {j k : ℕ} (h : j + 2 ≤ k) (d : ℕ) :
    Commute (t j) (descProd t k d) := by
  induction d with
  | zero => simp
  | succ d ih => exact (hc j (k + d) (by omega)).mul_right ih

/-- A generator commutes with a descending product of generators of much smaller index. -/
theorem commute_descProd_of_gt {j k : ℕ} (d : ℕ) (h : k + d + 1 ≤ j) :
    Commute (t j) (descProd t k d) := by
  induction d with
  | zero => simp
  | succ d ih => exact (hc (k + d) j (by omega)).symm.mul_right (ih (by omega))

/-- A generator commutes with `pureGen t k d` when its index is much smaller than `k`. -/
theorem commute_pureGen_of_lt {j k : ℕ} (h : j + 2 ≤ k) (d : ℕ) :
    Commute (t j) (pureGen t k d) := by
  rw [pureGen_eq]
  have h1 := commute_descProd_of_lt hc (show j + 2 ≤ k + 1 by omega) d
  have h2 := hc j k h
  exact (h1.mul_right (h2.mul_right h2)).mul_right h1.inv_right

/-- A generator commutes with `pureGen t k d` when its index is much larger than `k + d`. -/
theorem commute_pureGen_of_gt {j k : ℕ} (d : ℕ) (h : k + d + 2 ≤ j) :
    Commute (t j) (pureGen t k d) := by
  rw [pureGen_eq]
  have h1 := commute_descProd_of_gt hc (j := j) (k := k + 1) d (by omega)
  have h2 := (hc k j (by omega)).symm
  exact (h1.mul_right (h2.mul_right h2)).mul_right h1.inv_right

end

section

variable {N : ℕ} (hc : ∀ i j, i + 2 ≤ j → Commute (t i) (t j))
  (hb : ∀ i, i + 1 < N → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
include hc hb

/-- Moving a generator through a descending product lowers its index by one. -/
theorem descProd_mul_gen {k d i : ℕ} (hi : i + 1 < d) (hN : k + d ≤ N) :
    descProd t k d * t (k + i + 1) = t (k + i) * descProd t k d := by
  have H : Garside.ArtinFamily t N := ⟨fun a b h _ => (hc a b h).eq, hb⟩
  exact (H.shifted k).descProd_mul (i := i) hi (by omega)

/-- A generator whose index lies strictly between `k` and `k + d` commutes with `pureGen t k d`. -/
theorem commute_pureGen_mid {k d j : ℕ} (h1 : k < j) (h2 : j < k + d) (hN : k + d < N) :
    Commute (t j) (pureGen t k d) := by
  have H : Garside.ArtinFamily t N := ⟨fun a b h _ => (hc a b h).eq, hb⟩
  exact (H.commute_band_of_inside (k := d + 1) h1 (by omega) (by omega)).pow_right 2

/-- Conjugation by `t k` turns `A_{k, m}` into `A_{k + 1, m}`. -/
theorem conj_pureGen_self {k e : ℕ} (hN : k + e + 1 < N) :
    t k * pureGen t k (e + 1) * (t k)⁻¹ = pureGen t (k + 1) e := by
  have H : Garside.ArtinFamily t N := ⟨fun a b h _ => (hc a b h).eq, hb⟩
  rw [pureGen, pureGen, H.band_succ_left (by omega)]
  simp only [pow_two]; group

/-- Conjugation by `t k` turns `A_{k + 1, m}` into `A_{k + 1, m}⁻¹ A_{k, m} A_{k + 1, m}`. -/
theorem conj_pureGen_succ {k e : ℕ} (hN : k + e + 1 < N) :
    t k * pureGen t (k + 1) e * (t k)⁻¹ =
      (pureGen t (k + 1) e)⁻¹ * pureGen t k (e + 1) * pureGen t (k + 1) e := by
  have H : Garside.ArtinFamily t N := ⟨fun a b h _ => (hc a b h).eq, hb⟩
  let b := Garside.band t (k + 1) (e + 1)
  let c := Garside.band t k (e + 2)
  have hc₁ : c = b * t k * b⁻¹ := by
    simpa [b, c, Nat.add_comm 1 (e + 1)] using H.band_add (r := k) (k := 1) (l := e + 1)
      (by omega) (by omega) (by omega)
  have hc₂ : c = (t k)⁻¹ * b * t k := H.band_succ_left (by omega)
  have hab : t k * b * t k = b * t k * b := by
    have h := congrArg (fun x => t k * x * b) (hc₁.symm.trans hc₂)
    simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, inv_mul_cancel, mul_one] using h
  change t k * b ^ 2 * (t k)⁻¹ = (b ^ 2)⁻¹ * c ^ 2 * b ^ 2
  have h : t k * b * (t k)⁻¹ = b⁻¹ * t k * b := by
    apply mul_left_cancel (a := b)
    rw [← mul_assoc, ← mul_assoc, ← hab, mul_inv_cancel_right]
    group
  rw [hc₁, pow_two, pow_two, ← mul_assoc, ← mul_assoc]
  calc _ = (t k * b * (t k)⁻¹) * (t k * b * (t k)⁻¹) := by group
       _ = _ := by rw [h]; group

end

end Combing

end CatLib.ArtinBraid

/-!
### Conjugates of a letter in a free group

If two conjugates `w x_m w⁻¹` and `w' x_m w'⁻¹` of a letter of a free group are equal, then `w`
and `w'` have the same image in the quotient in which the letter `x_m` is killed. The proof lets
the free group act on its integral group ring by affine maps, `x_m` by `v ↦ v + 1` and every
other letter by left multiplication; the image of `0` under `w x_m w⁻¹` is then the image of `w`
in the quotient (this is the derivative of Fox with respect to `x_m`).
-/

namespace CatLib.ArtinBraid

namespace Combing

/-- The endomorphism of the free group on the natural numbers that kills the letter `x_m` and
fixes the other letters. -/
def killHom (m : ℕ) : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => if i = m then 1 else FreeGroup.of i

/-- The endomorphism `killHom m` kills the letter `x_m`. -/
@[simp]
theorem killHom_of_self (m : ℕ) : killHom m (FreeGroup.of m) = 1 := by
  simp [killHom]

/-- The endomorphism `killHom m` fixes the letters other than `x_m`. -/
theorem killHom_of_ne {m i : ℕ} (h : i ≠ m) : killHom m (FreeGroup.of i) = FreeGroup.of i := by
  simp [killHom, h]

/-- The action of the free group on its integral group ring by affine maps in which the letter
`x_m` acts by `v ↦ v + 1` and every other letter by left multiplication. -/
noncomputable def foxPerm (m : ℕ) :
    FreeGroup ℕ →* Equiv.Perm (MonoidAlgebra ℤ (FreeGroup ℕ)) :=
  FreeGroup.lift fun i =>
    if i = m then Equiv.addRight 1
    else Units.mulLeft (Units.map (MonoidAlgebra.of ℤ (FreeGroup ℕ)) (toUnits (FreeGroup.of i)))

/-- The maps of `foxPerm m` are affine, with linear part the left multiplication by the image of
the group element in the quotient by `x_m`. -/
theorem foxPerm_add (m : ℕ) (g : FreeGroup ℕ) (v u : MonoidAlgebra ℤ (FreeGroup ℕ)) :
    foxPerm m g (v + u) = foxPerm m g v + MonoidAlgebra.of ℤ (FreeGroup ℕ) (killHom m g) * u := by
  induction g using FreeGroup.induction_on generalizing v u with
  | one => simp only [map_one, Equiv.Perm.one_apply, one_mul]
  | of i =>
    by_cases h : i = m
    · subst h
      simp only [killHom_of_self, map_one, one_mul]
      simp [foxPerm, add_right_comm]
    · simp [foxPerm, h, killHom_of_ne h, mul_add]
  | inv_of i _ =>
    by_cases h : i = m
    · subst h
      simp only [map_inv, killHom_of_self, inv_one, map_one, one_mul]
      simp [foxPerm, add_right_comm]
    · simp [foxPerm, h, killHom_of_ne h, mul_add]
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hy, hx, map_mul, map_mul, mul_assoc]

/-- The image of `0` under the affine map of a conjugate `w x_m w⁻¹` is the image of `w` in the
quotient by `x_m`. -/
theorem foxPerm_conj (m : ℕ) (w : FreeGroup ℕ) :
    foxPerm m (w * FreeGroup.of m * w⁻¹) 0 = MonoidAlgebra.of ℤ (FreeGroup ℕ) (killHom m w) := by
  have h1 : foxPerm m (FreeGroup.of m) (foxPerm m w⁻¹ 0) = foxPerm m w⁻¹ 0 + 1 := by
    simp [foxPerm]
  rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, h1, foxPerm_add,
    ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply, zero_add,
    mul_one]

/-- Equal conjugates of the letter `x_m` have conjugating elements with the same image in the
quotient by `x_m`. -/
theorem killHom_eq_of_conj_eq {m : ℕ} {w w' : FreeGroup ℕ}
    (h : w * FreeGroup.of m * w⁻¹ = w' * FreeGroup.of m * w'⁻¹) : killHom m w = killHom m w' := by
  have h1 := foxPerm_conj m w
  rw [h, foxPerm_conj] at h1
  exact (MonoidAlgebra.of_injective h1).symm

end Combing

end CatLib.ArtinBraid

/-!
## The Artin generators as a family indexed by the natural numbers

To avoid arithmetic in `Fin (n - 1)`, the Artin generators of the braid group on `n` strands are
extended to a family `CatLib.ArtinBraid.Combing.adjacent n : ℕ → GroupOn n` that is `1` outside the range of
the indices. The family satisfies far commutation everywhere and the braid relation inside the
range, so the word identities of the first part apply to it. The conjugates
`pureGen (adjacent n) k d` are the pure braids `CatLib.ArtinBraid.Pure.A k (k + d + 1)`.
-/

namespace CatLib.ArtinBraid

namespace Combing

open GroupOn

/-- The inclusion `B_n → B_{n+1}` preserves the generators. -/
theorem inclSucc_gen {n i : ℕ} (h : i < n - 1) : inclSucc n (adjacent n i) = adjacent (n + 1) i := by
  simpa using insert_adjacent (N := n+1) (k := 0) (n := n) (by omega) i (by omega)

/-- Induction on braids: a property that holds for `1` and is preserved by right multiplication
with the generators and their inverses holds for all braids. -/
theorem gen_induction {n : ℕ} {C : GroupOn n → Prop} (one : C 1)
    (mul_gen : ∀ g i, i < n - 1 → C g → C (g * adjacent n i))
    (mul_gen_inv : ∀ g i, i < n - 1 → C g → C (g * (adjacent n i)⁻¹)) (g : GroupOn n) : C g := by
  have hg : g ∈ Subgroup.closure (Set.range (σ : Fin (n - 1) → GroupOn n)) := by
    rw [closure_range_σ]
    trivial
  induction hg using Subgroup.closure_induction_right with
  | one => exact one
  | mul_right x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    rw [← (show adjacent _ i.val = σ i from adjacent_eq _)]
    exact mul_gen x i.val i.isLt ih
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨i, rfl⟩ := hy
    rw [← (show adjacent _ i.val = σ i from adjacent_eq _)]
    exact mul_gen_inv x i.val i.isLt ih

/-- The permutation of a generator inside the range is a transposition of neighbours. -/
theorem endpointPerm_gen {n i : ℕ} (h : i < n - 1) :
    endpointPerm n (adjacent n i) = Equiv.swap ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [adjacent_of_lt h, endpointPerm_σ_eq_swap]

/-- The pure braid `A k (k + d + 1)` is the conjugate `pureGen (adjacent n) k d`. -/
theorem pureGen_gen_eq_A {n : ℕ} (k d : ℕ) (h : k + d + 1 < n) :
    pureGen (adjacent n) k d = Pure.A (⟨k, by omega⟩ : Fin n) ⟨k + d + 1, h⟩ := by
  induction d with
  | zero =>
    have h1 := Pure.A_adjacent (n := n) ⟨k, by omega⟩
    simp only at h1
    rw [pureGen_zero, adjacent_of_lt (show k < n - 1 by omega), ← pow_two, ← h1]
  | succ d ih =>
    have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + d + 1, by omega⟩ := by
      simp [Fin.lt_def]
    have h2 := Pure.A_succ_right hlt (show k + d + 1 + 1 < n by omega)
    simp only at h2
    rw [pureGen_succ, ih (by omega), adjacent_of_lt (show k + d + 1 < n - 1 by omega)]
    exact h2.symm

end Combing

end CatLib.ArtinBraid

/-!
## Artin's action of the braid group on the free group

The braid group on `n` strands acts on the free group on `n` letters: the generator `σ i` acts by
`x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}` and fixes the other letters. With this
convention, conjugation of the pure braids `A_{k, n}` of `B_{n+1}` by a braid of `B_n` is Artin's
action on the letters `x_k`.

For computations the same action is also defined on the free group on the natural numbers
(`CatLib.ArtinBraid.Combing.artinNat`), where it is compatible with the inclusions `B_n → B_{n+1}`; the two
versions correspond under the inclusion of the letters `Fin n → ℕ`.
-/

namespace CatLib.ArtinBraid

open GroupOn

namespace Combing

/-- Artin's action of the braid group on `n` strands on the free group on the natural numbers:
`σ i` acts by `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}`. -/
def artinNat (n : ℕ) : GroupOn n →* MulAut (FreeGroup ℕ) :=
  (artinAction n).comp (mirror n).toMonoidHom

@[simp] theorem artinNat_σ {n : ℕ} (i : Fin (n - 1)) :
    artinNat n (σ i) = (artinAut i.val)⁻¹ := by simp [artinNat, artinAction_σ]

theorem artinNat_gen {n i : ℕ} (h : i < n - 1) : artinNat n (adjacent n i) = (artinAut i)⁻¹ := by
  rw [adjacent_of_lt h, artinNat_σ]

theorem artinAut_inv_apply (i x : ℕ) :
    (artinAut i)⁻¹ (FreeGroup.of x) = FreeGroup.artinInvHom i (i + 1) (FreeGroup.of x) := rfl

/-- The action on the free group on the natural numbers is compatible with the inclusion
`B_n → B_{n+1}`. -/
theorem artinNat_inclSucc (n : ℕ) (β : GroupOn n) :
    artinNat (n + 1) (inclSucc n β) = artinNat n β := by
  have h : (artinNat (n + 1)).comp (inclSucc n) = artinNat n := by
    apply GroupOn.hom_ext
    intro i
    simp
  exact DFunLike.congr_fun h β

/-- A braid on `n` strands fixes the letters `x_k` with `n ≤ k`. -/
theorem artinNat_of_ge {n : ℕ} (β : GroupOn n) {k : ℕ} (hk : n ≤ k) :
    artinNat n β (FreeGroup.of k) = FreeGroup.of k := by
  exact artinAction_of_ge (mirror n β) hk

end Combing

namespace GroupOn

open Combing

/-- Artin's action of the braid group on `n` strands on the free group on `n` letters: the
generator `σ i` acts by `x_i ↦ x_{i+1}`, `x_{i+1} ↦ x_{i+1}⁻¹ x_i x_{i+1}` and fixes the other
letters. -/
def artin (n : ℕ) : GroupOn n →* MulAut (FreeGroup (Fin n)) :=
  (exists_artinRepresentation n).choose.comp (mirror n).toMonoidHom

theorem artin_σ_apply {n : ℕ} (i : Fin (n - 1)) (x : FreeGroup (Fin n)) :
    artin n (σ i) x =
      FreeGroup.artinInvHom (⟨i.val, by omega⟩ : Fin n) ⟨i.val + 1, by omega⟩ x := by
  rw [artin, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, mirror_σ, map_inv,
    MulAut.inv_apply, MulEquiv.symm_apply_eq, (exists_artinRepresentation n).choose_spec]
  exact (DFunLike.congr_fun (FreeGroup.artinHom_comp_artinInvHom
    (a := (⟨i.val, by omega⟩ : Fin n)) (b := ⟨i.val + 1, by omega⟩) (by simp)) x).symm

theorem map_val_artin {n : ℕ} (β : GroupOn n) (x : FreeGroup (Fin n)) :
    FreeGroup.map Fin.val (artin n β x) = artinNat n β (FreeGroup.map Fin.val x) :=
  map_val_artinRepresentation (exists_artinRepresentation n).choose_spec (mirror n β) x

end GroupOn

end CatLib.ArtinBraid

/-!
## Artin's action of the pure braid generators

The value of Artin's action of the pure braid `A_{k, m}` on every letter of the free group, and
its consequence: modulo the letter `x_m`, the braid `A_{k, m}` acts trivially.
-/

namespace CatLib.ArtinBraid

open GroupOn

namespace Combing

/-- The image of the letter `x_i` under Artin's action of the pure braid `A_{k, m}`, `k < m`:
`x_k ↦ x_m⁻¹ x_k x_m`, `x_m ↦ (x_k x_m)⁻¹ x_m (x_k x_m)`, the letters strictly between `k` and
`m` are conjugated by `x_m⁻¹ x_k⁻¹ x_m x_k`, and the other letters are fixed. -/
def pureFun (k m i : ℕ) : FreeGroup ℕ :=
  if i < k then FreeGroup.of i
  else if i = k then (FreeGroup.of m)⁻¹ * FreeGroup.of k * FreeGroup.of m
  else if i < m then
    ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k) * FreeGroup.of i *
      ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k)⁻¹
  else if i = m then
    (FreeGroup.of k * FreeGroup.of m)⁻¹ * FreeGroup.of m * (FreeGroup.of k * FreeGroup.of m)
  else FreeGroup.of i

/-- The substitution `pureFun k m` fixes the letters before `x_k`. -/
theorem pureFun_of_lt {k m i : ℕ} (h : i < k) : pureFun k m i = FreeGroup.of i := by
  simp [pureFun, h]

/-- The substitution `pureFun k m` sends `x_k` to `x_m⁻¹ x_k x_m`. -/
theorem pureFun_left (k m : ℕ) :
    pureFun k m k = (FreeGroup.of m)⁻¹ * FreeGroup.of k * FreeGroup.of m := by
  simp [pureFun]

/-- The substitution `pureFun k m` conjugates the letters strictly between `x_k` and `x_m` by
`x_m⁻¹ x_k⁻¹ x_m x_k`. -/
theorem pureFun_mid {k m i : ℕ} (h1 : k < i) (h2 : i < m) :
    pureFun k m i =
      ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k) *
        FreeGroup.of i *
        ((FreeGroup.of m)⁻¹ * (FreeGroup.of k)⁻¹ * FreeGroup.of m * FreeGroup.of k)⁻¹ := by
  simp [pureFun, h2, Nat.not_lt.2 h1.le, h1.ne']

/-- The substitution `pureFun k m` sends `x_m` to `(x_k x_m)⁻¹ x_m (x_k x_m)`, for `k < m`. -/
theorem pureFun_right {k m : ℕ} (h : k < m) :
    pureFun k m m =
      (FreeGroup.of k * FreeGroup.of m)⁻¹ * FreeGroup.of m *
        (FreeGroup.of k * FreeGroup.of m) := by
  simp [pureFun, Nat.not_lt.2 h.le, h.ne']

/-- The substitution `pureFun k m` fixes the letters after `x_m`, for `k < m`. -/
theorem pureFun_of_gt {k m i : ℕ} (hk : k < m) (h : m < i) : pureFun k m i = FreeGroup.of i := by
  have h1 : ¬i < k := by omega
  have h2 : i ≠ k := by omega
  have h3 : ¬i < m := by omega
  have h4 : i ≠ m := by omega
  simp [pureFun, h1, h2, h3, h4]

/-- Artin's action of the pure braid `A_{k, k + d + 1}` on the letters of the free group. -/
theorem artinNat_pureGen {n k d : ℕ} (h : k + d + 1 < n) (i : ℕ) :
    artinNat n (pureGen (adjacent n) k d) (FreeGroup.of i) = pureFun k (k + d + 1) i := by
  induction d generalizing i with
  | zero =>
    have hk : k < n - 1 := by omega
    have hne : k ≠ k + 1 := by omega
    rw [pureGen_zero, map_mul, MulAut.mul_apply, artinNat_gen hk, artinAut_inv_apply]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [FreeGroup.artinInvHom_of_ne (by omega) (by omega), artinAut_inv_apply,
        FreeGroup.artinInvHom_of_ne (by omega) (by omega), pureFun_of_lt hi]
    · rw [FreeGroup.artinInvHom_of_left, artinAut_inv_apply, FreeGroup.artinInvHom_of_right hne, pureFun_left]
    · rcases Nat.lt_or_ge (i + 0) (k + 0 + 2) with hi2 | hi2
      · obtain rfl : i = k + 1 := by omega
        rw [FreeGroup.artinInvHom_of_right hne, map_mul, map_mul, map_inv, artinAut_inv_apply, artinAut_inv_apply,
          FreeGroup.artinInvHom_of_right hne, FreeGroup.artinInvHom_of_left, pureFun_right (by omega)]
        group
      · rw [FreeGroup.artinInvHom_of_ne (by omega) (by omega), artinAut_inv_apply,
          FreeGroup.artinInvHom_of_ne (by omega) (by omega), pureFun_of_gt (by omega) (by omega)]
  | succ d ih =>
    have hm : k + d + 1 < n - 1 := by omega
    have hne : k + d + 1 ≠ k + d + 1 + 1 := by omega
    have ih' := ih (by omega)
    have hk1 : k ≠ k + d + 1 := by omega
    have hk2 : k ≠ k + d + 1 + 1 := by omega
    show artinNat n (pureGen (adjacent n) k (d + 1)) (FreeGroup.of i) = pureFun k (k + d + 1 + 1) i
    rw [pureGen_succ, map_mul, map_mul, map_inv, MulAut.mul_apply, MulAut.mul_apply,
      artinNat_gen hm, inv_inv, artinAut_apply]
    rcases lt_trichotomy i k with hi | rfl | hi
    · rw [FreeGroup.artinHom_of_ne (by omega) (by omega), ih', pureFun_of_lt hi, artinAut_inv_apply,
        FreeGroup.artinInvHom_of_ne (by omega) (by omega), pureFun_of_lt hi]
    · rw [FreeGroup.artinHom_of_ne (by omega) (by omega), ih', pureFun_left, pureFun_left]
      simp only [map_mul, map_inv, artinAut_inv_apply, FreeGroup.artinInvHom_of_left, FreeGroup.artinInvHom_of_ne hk1 hk2]
    · rcases lt_trichotomy i (k + d + 1) with hi2 | rfl | hi2
      · rw [FreeGroup.artinHom_of_ne (by omega) (by omega), ih', pureFun_mid hi hi2,
          pureFun_mid hi (by omega)]
        simp only [map_mul, map_inv, artinAut_inv_apply, FreeGroup.artinInvHom_of_left, FreeGroup.artinInvHom_of_ne hk1 hk2,
          FreeGroup.artinInvHom_of_ne (show i ≠ k + d + 1 by omega) (show i ≠ k + d + 1 + 1 by omega)]
      · rw [FreeGroup.artinHom_of_left, pureFun_mid (by omega) (by omega)]
        simp only [map_mul, map_inv, ih', pureFun_right hi,
          pureFun_of_gt hi (show k + d + 1 < k + d + 1 + 1 by omega), artinAut_inv_apply,
          FreeGroup.artinInvHom_of_left, FreeGroup.artinInvHom_of_right hne, FreeGroup.artinInvHom_of_ne hk1 hk2]
        group
      · rcases Nat.lt_or_ge i (k + d + 1 + 2) with hi3 | hi3
        · obtain rfl : i = k + d + 1 + 1 := by omega
          rw [FreeGroup.artinHom_of_right hne, ih', pureFun_right (by omega),
            pureFun_right (by omega)]
          simp only [map_mul, map_inv, artinAut_inv_apply, FreeGroup.artinInvHom_of_left, FreeGroup.artinInvHom_of_ne hk1 hk2]
        · rw [FreeGroup.artinHom_of_ne (by omega) (by omega), ih', pureFun_of_gt (by omega) (by omega),
            artinAut_inv_apply, FreeGroup.artinInvHom_of_ne (by omega) (by omega),
            pureFun_of_gt (by omega) (by omega)]

end Combing

end CatLib.ArtinBraid
