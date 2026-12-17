/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation

/-! # Sparse action matrices of the type A₃ Fibonacci Hecke ring

A color moves a vertex to its mate and adds a loop at the higher endpoint.
The sparse recursion below computes the entries of genuine matrix products.
This lets us check the relations and read off diagonal multiplicities with the
Lean kernel, without expanding dense matrix products.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

/-- The colors are indexed by `0, 1, 2` in the order `Y₁, Y₂, Y₃`. -/
abbrev Color := Fin 3

abbrev s₁ : Color := 0
abbrev s₂ : Color := 1
abbrev s₃ : Color := 2

/-- A triple of neighbor maps and the common height above a minimum. -/
structure Triple (n : ℕ) where
  mate : Color → Fin n → Fin n
  height : Fin n → ℕ

namespace Triple

variable {n m : ℕ} (T : Triple n)

/-- Matrix of a color, with diagonal entry `1` precisely at the upper endpoint. -/
def N (c : Color) : Matrix (Fin n) (Fin n) ℕ := Matrix.of fun i j =>
  (if T.mate c i = j then 1 else 0) +
    (if T.height (T.mate c i) < T.height i ∧ i = j then 1 else 0)

/-- Action of the word `c₁…cₖ` by `N c₁ * … * N cₖ`. -/
def product (w : List Color) : Matrix (Fin n) (Fin n) ℕ :=
  (w.map T.N).prod

/-- Count the paths of color sequence `w` from `i` to `j`, allowing loops. -/
def paths : List Color → Fin n → Fin n → ℕ
  | [], i, j => if i = j then 1 else 0
  | c :: w, i, j => paths w (T.mate c i) j +
      if T.height (T.mate c i) < T.height i then paths w i j else 0

theorem product_apply (w : List Color) (i j : Fin n) :
    T.product w i j = T.paths w i j := by
  induction w generalizing i with
  | nil => simp [product, paths, Matrix.one_apply]
  | cons c w ih =>
    change (T.N c * T.product w) i j = _
    rw [Matrix.mul_apply, paths]
    simp only [N, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    by_cases h : T.height (T.mate c i) < T.height i <;>
      simp [h, ite_mul, ih]

/-- An oriented perfect matching whose edges raise the height by one. -/
def Matching : Prop :=
  ∀ c i, T.mate c (T.mate c i) = i ∧
    (T.height (T.mate c i) = T.height i + 1 ∨ T.height i = T.height (T.mate c i) + 1)

instance : Decidable T.Matching := by unfold Matching; infer_instance

/-- Strict descent in the vertex numbering gives a spanning tree rooted at zero. -/
def Descent : Prop :=
  ∀ i : Fin n, i.val ≠ 0 → ∃ c, T.mate c i < i

instance : Decidable T.Descent := by unfold Descent; infer_instance

/-- All vertices are joined by paths of simple edges. -/
def Connected : Prop :=
  ∀ i j : Fin n, Relation.ReflTransGen (fun a b => ∃ c, T.mate c a = b) i j

theorem connected (h : T.Matching) (d : T.Descent) : T.Connected := by
  let R := fun a b => ∃ c, T.mate c a = b
  intro i j
  let z : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  have aux (a : Fin n) : Relation.ReflTransGen R a z ∧ Relation.ReflTransGen R z a := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      by_cases ha : a.val = 0
      · have : a = z := Fin.ext ha
        exact this ▸ ⟨.refl, .refl⟩
      obtain ⟨c, hc⟩ := d a ha
      obtain ⟨p, q⟩ := ih _ hc
      exact ⟨p.head ⟨c, rfl⟩, q.tail ⟨c, (h c a).1⟩⟩
  exact (aux i).1.trans (aux j).2

theorem symmetric (h : T.Matching) (c : Color) :
    (T.N c).transpose = T.N c := by
  ext i j
  have h₁ : T.mate c j = i ↔ T.mate c i = j :=
    ⟨fun e => e ▸ (h c j).1, fun e => e ▸ (h c i).1⟩
  by_cases hij : i = j
  · subst j; rfl
  simp [N, h₁, hij, Ne.symm hij]

theorem quadratic (h : T.Matching) (c : Color) :
    T.N c * T.N c = 1 + T.N c := by
  ext i j
  have hp := T.product_apply [c,c] i j
  simp only [product, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hp
  rw [hp, Matrix.add_apply, Matrix.one_apply]
  obtain ⟨e, hlo | hhi⟩ := h c i
  · simp [paths, N, e, hlo]
  · have hlt : T.height (T.mate c i) < T.height i := by omega
    simp [paths, N, e, hlt, Nat.not_lt_of_le hlt.le]

/-- The commuting pair and both length-three braid relations. -/
def Braids : Prop :=
  T.N s₁ * T.N s₃ = T.N s₃ * T.N s₁ ∧
  T.N s₁ * T.N s₂ * T.N s₁ = T.N s₂ * T.N s₁ * T.N s₂ ∧
  T.N s₂ * T.N s₃ * T.N s₂ = T.N s₃ * T.N s₂ * T.N s₃

/-- Path-count certificate for the three matrix identities in `Braids`. -/
def BraidCheck : Prop :=
  ∀ i j, T.paths [s₁,s₃] i j = T.paths [s₃,s₁] i j ∧
    T.paths [s₁,s₂,s₁] i j = T.paths [s₂,s₁,s₂] i j ∧
    T.paths [s₂,s₃,s₂] i j = T.paths [s₃,s₂,s₃] i j

instance : Decidable T.BraidCheck := by unfold BraidCheck; infer_instance

theorem braids (h : T.BraidCheck) : T.Braids := by
  have e (u v : List Color) (h : ∀ i j, T.paths u i j = T.paths v i j) :
      T.product u = T.product v := by
    ext i j
    simp only [product_apply, h]
  refine ⟨?_, ?_, ?_⟩
  · simpa [product] using e [s₁,s₃] [s₃,s₁] fun i j => (h i j).1
  · simpa [product, mul_assoc] using e [s₁,s₂,s₁] [s₂,s₁,s₂] fun i j => (h i j).2.1
  · simpa [product, mul_assoc] using e [s₂,s₃,s₂] [s₃,s₂,s₃] fun i j => (h i j).2.2

/-- The square components of colors `1,3`, counted at their unique lower corners. -/
def squares : ℕ :=
  (List.finRange n).countP fun i => decide
    (T.mate s₁ i ≠ T.mate s₃ i ∧ T.height i < T.height (T.mate s₁ i) ∧
      T.height i < T.height (T.mate s₃ i))

/-- Exchange the endpoint labels, fixing the middle generator. -/
def exchange : Triple n :=
  ⟨![T.mate s₃, T.mate s₂, T.mate s₁], T.height⟩

/-- Simultaneous permutation of the rows and columns of all three matrices. -/
def Isomorphic (U : Triple m) : Prop :=
  ∃ e : Fin n ≃ Fin m, ∀ c i j, T.N c i j = U.N c (e i) (e j)

theorem product_congr {U : Triple m} (e : Fin n ≃ Fin m)
    (he : ∀ c i j, T.N c i j = U.N c (e i) (e j))
    (w : List Color) (i j : Fin n) : T.product w i j = U.product w (e i) (e j) := by
  induction w generalizing i with
  | nil => simp [product, Matrix.one_apply]
  | cons c w ih =>
    change (T.N c * T.product w) i j = (U.N c * U.product w) (e i) (e j)
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun k => by rw [he, ih]

/-- A loop-free vertex supporting `[121]`. This separates the two pairs of
equal-rank examples without using any information on their lifts. -/
def supports121 : Prop :=
  ∃ i, (∀ c, T.N c i i = 0) ∧ T.paths [s₁,s₂,s₁] i i = 1

instance : Decidable T.supports121 := by unfold supports121; infer_instance

theorem supports121_congr {U : Triple m} (h : T.Isomorphic U) :
    T.supports121 ↔ U.supports121 := by
  obtain ⟨e, he⟩ := h
  unfold supports121
  simp_rw [← product_apply, he, T.product_congr e he]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨e.symm i, by simpa using hi⟩

end Triple

end CatLib.MoritaClassification.Actions
