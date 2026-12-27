/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:02:55 +08:00
-/
module

public import Mathlib.RingTheory.Noetherian.Basic

/-! # Ascending chains and degree-two operators

If a degree-two operator commutes with a family of operators including
itself, the graded ascending chain condition lifts from its cokernel.
The argument uses the double sequence of inverse images under the powers
of the operator. Stabilization on the diagonal and on finitely many columns
gives a single bound for every column.
-/

@[expose] public section
namespace CatLib.GradedChain

variable {k ι : Type*} [Field k] {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
    [∀ n, Module k (V n)] (T : ι → ∀ n, V n →ₗ[k] V (n+2))

/-- A graded subspace invariant under all the operators. -/
def Stable (S : ∀ n, Submodule k (V n)) : Prop :=
  ∀ i n x, x ∈ S n → T i n x ∈ S (n+2)

/-- Every increasing chain of invariant graded subspaces stabilizes. -/
def Acc : Prop :=
  ∀ S : ℕ → ∀ n, Submodule k (V n), Monotone S → (∀ m, Stable T (S m)) →
    ∃ m, ∀ l, S l ≤ S m

/-- The homogeneous pieces of the image of a degree-two operator. -/
def Image (d : ∀ n, V n →ₗ[k] V (n+2)) : ∀ n, V n → Prop
  | 0, x => x = 0
  | 1, x => x = 0
  | n+2, x => ∃ y, d n y = x

variable {T} {d : ∀ n, V n →ₗ[k] V (n+2)}

private def pull (d : ∀ n, V n →ₗ[k] V (n+2)) (S : ∀ n, Submodule k (V n)) :
    ℕ → ∀ n, Submodule k (V n)
  | 0 => S
  | j+1 => fun n => (pull d S j (n+2)).comap (d n)

private theorem pull_mono {A B : ∀ n, Submodule k (V n)} (h : A ≤ B) (j : ℕ) :
    pull d A j ≤ pull d B j := by
  induction j with
  | zero => exact h
  | succ j ih => exact fun n => Submodule.comap_mono (ih (n+2))

private theorem pull_stable (comm : ∀ i n x, d (n+2) (T i n x) = T i (n+2) (d n x))
    {A : ∀ n, Submodule k (V n)} (h : Stable T A) (j : ℕ) :
    Stable T (pull d A j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro i n x hx
    change d (n+2) (T i n x) ∈ pull d A j (n+2+2)
    rw [comm]
    exact ih i _ _ hx

/-- The ACC can be tested modulo one of the commuting operators. -/
theorem acc_of_image (b : ι)
    (comm : ∀ i n x, T b (n+2) (T i n x) = T i (n+2) (T b n x))
    (h : ∀ S : ℕ → ∀ n, Submodule k (V n), Monotone S → (∀ m, Stable T (S m)) →
      ∃ m, ∀ l n x, x ∈ S l n → ∃ y ∈ S m n, Image (T b) n (x - y)) :
    Acc T := by
  intro S mono st
  let A l j := pull (T b) (S l) j
  have stable (l j) : Stable T (A l j) := pull_stable comm (st l) j
  have hor (l) : Monotone (A l) := monotone_nat_of_le_succ fun j n x hx =>
    stable l j b n x hx
  have vert (j) : Monotone (fun l => A l j) := fun _ _ e => pull_mono (mono e) j
  have diag : Monotone (fun l => A l l) := fun {i j} e =>
    (vert i e).trans (hor j e)
  obtain ⟨m, hm⟩ := h _ diag fun l => stable l l
  choose col hc using fun j => h _ (vert j) fun l => stable l j
  let N := max m ((Finset.range m).sup col)
  have lift (l j n : ℕ) (x : V n) (hx : x ∈ A l j n) :
      ∃ y ∈ A N j n, Image (T b) n (x - y) := by
    rcases lt_or_ge j m with hj | hj
    · obtain ⟨y, hy, e⟩ := hc j l n x hx
      have le : col j ≤ N := le_max_of_le_right (Finset.le_sup (Finset.mem_range.mpr hj))
      exact ⟨y, vert j le n hy, e⟩
    · obtain ⟨y, hy, e⟩ := hm (max l j) n x
        (hor _ (le_max_right _ _) n (vert j (le_max_left _ _) n hx))
      exact ⟨y, hor N hj n (vert m (le_max_left _ _) n hy), e⟩
  refine ⟨N, fun l n => ?_⟩
  suffices ∀ j, A l j n ≤ A N j n from this 0
  induction n using Nat.twoStepInduction with
  | zero =>
    intro j x hx
    obtain ⟨y,hy,e⟩ := lift l j 0 x hx
    exact (sub_eq_zero.mp e).symm ▸ hy
  | one =>
    intro j x hx
    obtain ⟨y,hy,e⟩ := lift l j 1 x hx
    exact (sub_eq_zero.mp e).symm ▸ hy
  | more n ih _ =>
    intro j x hx
    obtain ⟨y,hy,z,hz⟩ := lift l j (n+2) x hx
    by_cases small : l ≤ N
    · exact vert j small _ hx
    have hz' : z ∈ A l (j+1) n := by
      change T b n z ∈ A l j (n+2)
      rw [hz]
      exact Submodule.sub_mem _ hx (vert j (le_of_not_ge small) _ hy)
    have he : T b n z ∈ A N j (n+2) := ih (j+1) hz'
    rw [hz] at he
    simpa only [sub_add_cancel] using Submodule.add_mem _ he hy


/-- An invariant directed family indexed by finite subsets which covers
every homogeneous component already does so at a single finite subset. -/
theorem Acc.finite_support {α : Type*} (a : Acc T)
    (S : Finset α → ∀ n, Submodule k (V n)) (mono : Monotone S)
    (st : ∀ s, Stable T (S s)) (cover : ∀ n (x : V n), ∃ s, x ∈ S s n) :
    ∃ s, ∀ n (x : V n), x ∈ S s n := by
  classical
  by_contra! h
  choose d x miss using h
  choose b hb using fun s => cover (d s) (x s)
  let t : ℕ → Finset α := Nat.rec ∅ (fun _ s => s ∪ b s)
  have inc : Monotone t :=
    monotone_nat_of_le_succ fun _ => Finset.subset_union_left
  obtain ⟨m, hm⟩ := a _ (mono.comp inc) (fun i => st _)
  have hx : x (t m) ∈ S (t (m+1)) (d (t m)) :=
    mono (show b (t m) ⊆ t (m+1) from Finset.subset_union_right) _ (hb _)
  exact miss (t m) (hm (m+1) _ hx)

end CatLib.GradedChain
