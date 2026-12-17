/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:38:32 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungBottom
public import CatLib.RepresentationTheory.SpechtHarmonic

/-! # Restriction to words omitting the first row

A row-symmetric harmonic function supported on injections is determined
by the words avoiding the first row. Replace one first-row entry by
each color in turn. Terms moving it to a lower row are known by induction.
All nonzero terms staying in the first row are equal, and the original
word occurs among them.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv Function
variable {n r : ℕ} {p : Nat.Partition n} {k : Type} [Field k]

def topPositions (T : Tableau p) (x : Fin r → Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun i => T.row (x i) = 0

theorem fewer_top (T : Tableau p) (x : Fin r → Fin n) (i : Fin r) (a : Fin n)
    (hi : T.row (x i) = 0) (ha : T.row a ≠ 0) :
    (topPositions T (update x i a)).card < (topPositions T x).card := by
  apply Finset.card_lt_card
  refine ⟨?_,fun h => ?_⟩
  · intro j hj
    by_cases e : j = i
    · subst j; simp [topPositions,hi]
    simpa [topPositions,update_of_ne e] using hj
  · have := h (show i ∈ topPositions T x by simp [topPositions,hi])
    simp [topPositions,ha] at this

theorem swap_row {T : Tableau p} {a b : Fin n} (h : T.row a = T.row b) :
    swap a b ∈ T.rows := by
  intro x
  rcases eq_or_ne x a with rfl | ha
  · rw [swap_apply_left,h]
  rcases eq_or_ne x b with rfl | hb
  · rw [swap_apply_right,h]
  rw [swap_apply_of_ne_of_ne ha hb]

omit [Field k] in
theorem RowSymmetric.update_eq {T : Tableau p} {v : Colors k n r} (sym : RowSymmetric T v)
    (x : Fin r → Fin n) (i : Fin r) (a : Fin n)
    (row : T.row (x i) = T.row a) (hx : Injective x) (hu : Injective (update x i a)) :
    v (update x i a) = v x := by
  have e : update x i a = swap (x i) a ∘ x := by
    funext j
    by_cases h : j = i
    · subst j; simp
    rw [update_of_ne h,comp_apply]
    exact (swap_apply_of_ne_of_ne (hx.ne h) (fun t => h (hu (by
      rw [update_of_ne h,update_self,t])))).symm
  rw [e]
  exact sym ⟨_,swap_row row⟩ x

theorem determined_by_lower_words [CharZero k] {T : Tableau p} {v : Colors k n r}
    (sym : RowSymmetric T v) (harm : Harmonic v) (supp : InjectiveSupport v)
    (zero : ∀ x, Injective x → (∀ i, T.row (x i) ≠ 0) → v x = 0) : v = 0 := by
  classical
  funext x
  change v x = 0
  induction x using WellFounded.induction (measure (fun x => (topPositions T (r := r) x).card)).wf with
  | h x ih =>
    by_contra nz
    have inj : Injective x := Classical.byContradiction fun h => nz (supp x h)
    obtain ⟨i,hi⟩ : ∃ i, T.row (x i) = 0 := by
      by_contra! h
      exact nz (zero x inj h)
    let s := Finset.univ.filter fun a => v (update x i a) ≠ 0
    have mem : x i ∈ s := by simp [s,nz]
    have same : ∀ a ∈ s, v (update x i a) = v x := by
      intro a ha
      have hn := (Finset.mem_filter.mp ha).2
      have top : T.row a = 0 := by
        by_contra ne
        exact hn (ih _ (fewer_top T x i a hi ne))
      exact sym.update_eq x i a (hi.trans top.symm) inj (Classical.byContradiction fun h => hn (supp _ h))
    have he : ∑ a ∈ s, v (update x i a) = 0 := by
      rw [← harm x i]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun a h ha => by
        by_contra hn
        exact ha (Finset.mem_filter.mpr ⟨h,hn⟩)
    rw [Finset.sum_congr rfl same,Finset.sum_const,nsmul_eq_mul] at he
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨_,mem⟩).ne') nz) he

theorem determined_by_bottom [CharZero k] {v : Colors k n (depth p)}
    (sym : RowSymmetric (tableau p) v) (harm : Harmonic v) (supp : InjectiveSupport v)
    (zero : ∀ g : Perm (Fin (depth p)), v (bottom p ∘ g) = 0) : v = 0 := by
  apply determined_by_lower_words sym harm supp
  intro x inj h
  obtain ⟨g,rfl⟩ := bottom_word p x inj h
  exact zero g

end CatLib.Specht
