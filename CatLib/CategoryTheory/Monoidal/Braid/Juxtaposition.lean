/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:37:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ArtinBraid

/-! # Juxtaposition of Artin braids

The braid group is the presented group on adjacent crossings. Indices
count from the right. In a product the rightmost braid acts first.
All the operations are defined in the finite-strand groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.ArtinBraid
set_option backward.isDefEq.respectTransparency false

variable {n m k N M : ℕ}

@[elab_as_elim] theorem induction {P : GroupOn n → Prop} (x : GroupOn n)
    (one : P 1) (gen : ∀ i, P (generator n i))
    (mul : ∀ a b, P a → P b → P (a * b)) (inv : ∀ a, P a → P a⁻¹) : P x :=
  PresentedGroup.generated_by _ { carrier := P, mul_mem' := mul _ _, one_mem' := one, inv_mem' := inv _ } gen x

/-- The Artin generator at a natural index. Out-of-bounds indices
are assigned the identity. -/
def adjacent (n i : ℕ) : GroupOn n :=
  if h : i + 1 < n then generator n ⟨i, by omega⟩ else 1

theorem adjacent_eq (i : Fin (n - 1)) : adjacent n i = generator n i := by
  rw [adjacent, dite_eq_left (by omega)]

theorem adjacent_far (n i j : ℕ) (h : i + 1 < j) : Commute (adjacent n i) (adjacent n j) := by
  by_cases hj : j + 1 < n
  · rw [adjacent, adjacent, dite_eq_left hj, dite_eq_left (by omega)]
    exact PresentedGroup.mk_eq_mk_of_mul_inv_mem
      (x := FreeGroup.of (⟨i, by omega⟩ : Fin (n-1)) * FreeGroup.of (⟨j, by omega⟩ : Fin (n-1)))
      (y := FreeGroup.of (⟨j, by omega⟩ : Fin (n-1)) * FreeGroup.of (⟨i, by omega⟩ : Fin (n-1)))
      (Relation.distant _ _ h)
  · unfold adjacent; rw [dite_eq_right hj]
    exact Commute.one_right _

theorem adjacent_braid (n i : ℕ) (h : i + 2 < n) :
    adjacent n i * adjacent n (i+1) * adjacent n i =
      adjacent n (i+1) * adjacent n i * adjacent n (i+1) := by
  rw [adjacent, adjacent, dite_eq_left h, dite_eq_left (by omega)]
  let a : Fin (n-1) := ⟨i, by omega⟩
  let b : Fin (n-1) := ⟨i+1, by omega⟩
  exact PresentedGroup.mk_eq_mk_of_mul_inv_mem
    (x := FreeGroup.of a * FreeGroup.of b * FreeGroup.of a)
    (y := FreeGroup.of b * FreeGroup.of a * FreeGroup.of b)
    (Relation.adjacent _ _ rfl)

/-- Place an `n`-strand braid in the interval from `k` to `k+n` of `N` strands.
The map is taken to be trivial outside this range. -/
def insert (N k n : ℕ) : GroupOn n →* GroupOn N :=
  if h : k + n ≤ N then
    lift (fun i => adjacent N (k + i.val))
      (fun i j hij => (adjacent_far _ _ _ (by omega)).eq)
      (fun i j hij => by
        rw [show k + j.val = k + i.val + 1 by omega]
        exact adjacent_braid _ _ (by omega))
  else 1

theorem insert_generator (h : k + n ≤ N) (i : Fin (n - 1)) :
    insert N k n (generator n i) = adjacent N (k + i.val) := by
  rw [insert, dite_eq_left h]
  exact lift_generator ..

theorem insert_adjacent (h : k + n ≤ N) (i : ℕ) (hi : i+1 < n) :
    insert N k n (adjacent n i) = adjacent N (k + i) := by
  rw [adjacent, dite_eq_left hi, insert_generator h]

@[simp] theorem insert_zero (x : GroupOn n) : insert n 0 n x = x := by
  have e : insert n 0 n = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    rw [← show generator n i = PresentedGroup.of i from rfl, insert_generator (by omega),
      Nat.zero_add, adjacent_eq]
    rfl
  exact DFunLike.congr_fun e x

theorem insert_insert (hn : k + n ≤ N) (hm : m + N ≤ M) (x : GroupOn n) :
    insert M m N (insert N k n x) = insert M (m + k) n x := by
  suffices e : (insert M m N).comp (insert N k n) = insert M (m+k) n from DFunLike.congr_fun e x
  apply PresentedGroup.ext
  intro i
  change insert M m N (insert N k n (generator n i)) = insert M (m+k) n (generator n i)
  rw [insert_generator hn, insert_adjacent hm _ (by omega), insert_generator (by omega),
    Nat.add_assoc]

theorem insert_commute {i j : ℕ} (h : i+n ≤ j) (hj : j+m ≤ N) (a : GroupOn n) (b : GroupOn m) :
    Commute (insert N i n a) (insert N j m b) := by
  induction a using induction with
  | one => rw [map_one]; exact .one_left _
  | inv a ih => rw [map_inv]; exact ih.inv_left
  | mul a c ha hc => rw [map_mul]; exact ha.mul_left hc
  | gen k =>
    rw [insert_generator (by omega)]
    induction b using induction with
    | one => rw [map_one]; exact .one_right _
    | inv b ih => rw [map_inv]; exact ih.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
    | gen l =>
      rw [insert_generator hj]
      exact adjacent_far _ _ _ (by omega)

/-- Place the left braid at depth `m` and the right braid at depth zero. -/
def juxtapose (a : GroupOn n) (b : GroupOn m) : GroupOn (n+m) :=
  insert (n+m) m n a * insert (n+m) 0 m b

theorem insert_juxtapose (h : k + (n+m) ≤ N) (a : GroupOn n) (b : GroupOn m) :
    insert N k (n+m) (juxtapose a b) = insert N (k+m) n a * insert N k m b := by
  rw [juxtapose, map_mul, insert_insert (by omega) h, insert_insert (by omega) h, Nat.add_zero]

theorem juxtapose_mul (a b : GroupOn n) (c d : GroupOn m) :
    juxtapose (a * b) (c * d) = juxtapose a c * juxtapose b d := by
  simp only [juxtapose, map_mul, mul_assoc]
  rw [← mul_assoc _ _ (insert _ 0 m d),
    (insert_commute (i := 0) (j := m) (N := n+m) (by omega) (by omega) c b).symm.eq, mul_assoc]

end CatLib.ArtinBraid
