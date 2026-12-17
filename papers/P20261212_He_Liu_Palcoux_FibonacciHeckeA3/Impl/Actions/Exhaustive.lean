/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Regular
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Nonminimum

/-! # Exhausting the rooted actions by integral Gram inequalities

An alternative to graph search in §6. The diagonal vector `x` at a loop-free
simple has unit coordinate one, vanishes at the three generators and is
constant on inverse pairs. Thus it has thirteen free nonnegative coordinates.
For each integral combination of translates of the root, its squared norm
is nonnegative and *linear* in these coordinates. The certificate below
branches on successive integral coordinates and supplies a negative square
on every rejected branch, including the unbounded tails.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions.Exhaustive

open Matrix

/-- Coordinates 0 and 1 are fixed to one and zero. All other fibers are
orbits under inversion of the permutation. -/
def slot : Fin 24 → Fin 15 :=
  ![0,1,1,1,2,3,2,4,4,5,7,8,8,6,7,9,10,9,11,10,12,13,12,14]

private abbrev Witness := List (Fin 24 × ℤ)

private def lin (v : Witness) (f : Fin 24 → ℤ) : ℤ :=
  (v.map fun a => a.2 * f a.1).sum

private theorem lin_sum {ι : Type*} [Fintype ι] (v : Witness) (f : Fin 24 → ι → ℤ) :
    lin v (fun i => ∑ j, f i j) = ∑ j, lin v (fun i => f i j) := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Finset.sum_add_distrib, Finset.mul_sum]

private theorem lin_mul (v : Witness) (f : Fin 24 → ℤ) (z : ℤ) :
    lin v (fun i => f i * z) = lin v f * z := by
  induction v with
  | nil => simp [lin]
  | cons a v ih =>
    simp only [lin, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, add_mul, mul_assoc]

private def coeff (v : Witness) (i : Fin 15) : ℤ :=
  lin v fun a => lin v fun b =>
    (weighted (fun j => if slot j = i then 1 else 0) ((word a).reverse ++ word b) 0 : ℤ)

private theorem linearity (x : Fin 15 → ℕ) (u : List Color) :
    (weighted (fun j => x (slot j)) u 0 : ℤ) =
      ∑ i, (weighted (fun j => if slot j = i then 1 else 0) u 0 : ℤ) * x i := by
  simp only [weighted_eq, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  simp [mul_ite, ite_mul]

private theorem energy {ι : Type*} [Fintype ι] (F : Matrix (Fin 24) ι ℤ)
    (x : Fin 15 → ℕ) (h : ∀ a b, (F * Fᵀ) a b =
      (weighted (fun j => x (slot j)) ((word a).reverse ++ word b) 0 : ℤ)) (v : Witness) :
    0 ≤ ∑ i, coeff v i * x i := by
  have eq : lin v (fun a => lin v (fun b => (F * Fᵀ) a b)) =
      ∑ i, coeff v i * x i := by
    simp only [h, linearity, lin_sum, lin_mul, coeff]
  rw [← eq]
  simp only [Matrix.mul_apply, transpose_apply, lin_sum]
  apply Finset.sum_nonneg
  intro j _
  have hmul (z : ℤ) : lin v (fun b => z * F b j) = lin v (fun b => F b j) * z := by
    rw [← lin_mul]
    simp [mul_comm z]
  simp only [hmul]
  exact mul_self_nonneg _

private def candidate : Option Model → Fin 24 → ℕ
  | none => extraProfile
  | some r => r.profile

private inductive Tree where
  | keep (r : Option Model)
  | cut (v : Witness)
  | split (a b : Tree)

private def inc (lo : Fin 15 → ℕ) (k : ℕ) (i : Fin 15) : ℕ :=
  if i.val = k then lo i + 1 else lo i

private def check : Tree → ℕ → (Fin 15 → ℕ) → Bool
  | .keep r, k, lo => decide (15 ≤ k ∧ ∀ j, lo (slot j) = candidate r j)
  | .cut v, k, lo => decide ((∀ i : Fin 15, k ≤ i.val → coeff v i ≤ 0) ∧
      ((List.finRange 15).map fun i => coeff v i * (lo i : ℤ)).sum < 0)
  | .split a b, k, lo => check a (k+1) lo && check b k (inc lo k)

private theorem sound {ι : Type*} [Fintype ι] (F : Matrix (Fin 24) ι ℤ)
    (x : Fin 15 → ℕ) (h : ∀ a b, (F * Fᵀ) a b =
      (weighted (fun j => x (slot j)) ((word a).reverse ++ word b) 0 : ℤ))
    (t : Tree) (k : ℕ) (lo : Fin 15 → ℕ)
    (cert : check t k lo = true) (le : ∀ i, lo i ≤ x i)
    (fixed : ∀ i : Fin 15, i.val < k → lo i = x i) :
    ∃ r, ∀ j, x (slot j) = candidate r j := by
  induction t generalizing k lo with
  | keep r =>
    rw [check, decide_eq_true_eq] at cert
    exact ⟨r, fun j => (fixed _ (lt_of_lt_of_le (slot j).isLt cert.1)).symm.trans (cert.2 j)⟩
  | cut v =>
    rw [check, decide_eq_true_eq, ← Fin.sum_univ_def] at cert
    exfalso
    apply cert.2.not_ge
    apply (energy F x h v).trans
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i.val < k
    · rw [fixed i hi]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast le i) (cert.1 i (by omega))
  | split a b ha hb =>
    rw [check, Bool.and_eq_true] at cert
    by_cases eq : ∀ i : Fin 15, i.val = k → lo i = x i
    · exact ha _ _ cert.1 le fun i hi =>
        if lt : i.val < k then fixed i lt else eq i (by omega)
    push Not at eq
    obtain ⟨j, hj, ne⟩ := eq
    refine hb _ _ cert.2 ?_ ?_
    · intro i
      unfold inc
      split
      · have : i = j := Fin.ext (by omega)
        subst i
        exact Nat.succ_le_of_lt (lt_of_le_of_ne (le j) ne)
      exact le i
    intro i hi
    simp [inc, hi.ne, fixed i hi]

/-- A branch `split a b` tests equality at the current lower bound and
otherwise increments the lower bound. Each `cut` lists (word index, scalar)
pairs for the integral combination with negative squared length. -/
private def certificate : Tree :=
  (.split
    (.split
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.keep (some .r24))
                            (.cut [(15,-2),(20,1)]))
                          (.split
                            (.cut [(3,1),(4,-1),(6,-1),(7,1),(8,1),(9,-1),(11,1),(13,1),(14,1),(15,-1),(17,1),(19,1),(20,-2),(22,1)])
                            (.cut [(5,-2),(12,1)])))
                        (.cut [(4,-1),(9,-1),(13,1)]))
                      (.split
                        (.split
                          (.split
                            (.split
                              (.cut [(4,2),(8,-2),(20,-1)])
                              (.cut [(12,-2),(21,1)]))
                            (.split
                              (.split
                                (.keep (some .r10))
                                (.cut [(9,-2),(17,1)]))
                              (.cut [(5,-2),(12,1)])))
                          (.cut [(9,-1),(13,1)]))
                        (.cut [(2,-2),(11,1)])))
                    (.cut [(1,-1),(5,-1),(13,1)]))
                  (.cut [(3,-1),(5,-1),(9,1)]))
                (.cut [(1,-1),(5,-1),(8,1)]))
              (.cut [(1,-1),(6,-1),(7,1)]))
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.keep (some .r16'))
                              (.cut [(19,-2),(21,1)]))
                            (.split
                              (.split
                                (.cut [(0,-1),(1,-2),(3,-2),(5,-3),(9,1),(10,1),(13,1),(14,1),(15,1),(16,1),(17,1),(19,1),(20,-1),(21,1),(22,-1),(23,-1)])
                                (.cut [(9,-2),(17,1)]))
                              (.cut [(5,-2),(12,1)])))
                          (.cut [(2,-2),(7,-1),(8,2),(9,-2)]))
                        (.cut [(4,-2),(11,1)]))
                      (.cut [(2,-2),(6,-2),(7,-1),(8,2)]))
                    (.cut [(3,-1),(5,-1),(9,1)]))
                  (.cut [(2,-1),(4,-1),(5,1)]))
                (.split
                  (.split
                    (.cut [(1,-2),(3,-2),(7,2),(8,-1)])
                    (.cut [(2,-1),(4,-1),(5,1)]))
                  (.cut [(1,-1),(7,1)])))
              (.cut [(2,-2),(8,1)])))
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.keep (some .r16))
                              (.cut [(15,-2),(21,1)]))
                            (.split
                              (.split
                                (.cut [(2,-1),(6,-1),(7,-1),(9,1),(10,1),(12,-2),(13,1),(14,1),(15,1),(19,1),(21,-1)])
                                (.cut [(13,-2),(16,1)]))
                              (.cut [(5,-2),(12,1)])))
                          (.cut [(2,-2),(4,2),(6,-1),(13,-2)]))
                        (.cut [(8,-2),(11,1)]))
                      (.cut [(1,-1),(5,-1),(13,1)]))
                    (.cut [(1,-2),(4,-1),(5,-2),(6,2)]))
                  (.cut [(1,-1),(5,-1),(8,1)]))
                (.split
                  (.split
                    (.cut [(1,-2),(3,-2),(4,-1),(6,2)])
                    (.cut [(1,-1),(5,-1),(8,1)]))
                  (.cut [(1,-1),(7,1)])))
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.cut [(2,3),(4,-2),(6,1),(8,-1)])
                          (.split
                            (.split
                              (.split
                                (.cut [(0,-2),(2,-2),(5,1),(8,1),(9,1),(12,1),(13,1),(15,-1),(17,-1),(19,-1),(20,-1),(23,1)])
                                (.split
                                  (.cut [(2,5),(4,-3),(13,-2),(16,1)])
                                  (.cut [(5,-2),(12,1)])))
                              (.split
                                (.split
                                  (.cut [(4,-1),(10,-2),(14,2)])
                                  (.split
                                    (.split
                                      (.keep none)
                                      (.cut [(1,-1),(15,-1),(19,1)]))
                                    (.cut [(5,-2),(12,1)])))
                                (.cut [(1,1),(9,-1),(13,1)])))
                            (.cut [(4,2),(6,-1),(8,-2)])))
                        (.cut [(3,-2),(5,-2),(7,2),(8,-1)]))
                      (.cut [(1,-2),(4,-1),(5,-2),(6,2)]))
                    (.cut [(1,-2),(2,-2),(7,-1),(8,2)]))
                  (.cut [(1,-2),(3,-2),(6,1),(7,1)]))
                (.cut [(2,-2),(8,1)])))
            (.cut [(1,-2),(6,1)])))
        (.split
          (.split
            (.split
              (.cut [(7,-2),(13,1)])
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split
                                (.keep (some .r8'))
                                (.cut [(10,-2),(16,1)]))
                              (.cut [(2,3),(3,-3),(15,1)]))
                            (.cut [(4,3),(5,-3),(13,-1)]))
                          (.cut [(4,-2),(11,1)]))
                        (.cut [(1,-2),(7,-3),(13,2)]))
                      (.cut [(2,-1),(3,1),(9,-1)]))
                    (.cut [(4,-1),(5,1)]))
                  (.cut [(2,-1),(3,1),(6,-1)]))
                (.cut [(2,-2),(8,1)])))
            (.split
              (.split
                (.cut [(7,-2),(13,1)])
                (.split
                  (.split
                    (.split
                      (.cut [(2,2),(3,-2),(4,-1)])
                      (.cut [(4,1),(5,-1)]))
                    (.cut [(2,2),(3,-2),(6,1)]))
                  (.cut [(2,-2),(8,1)])))
              (.cut [(1,-2),(6,1)])))
          (.cut [(2,-1),(3,1)])))
      (.split
        (.split
          (.split
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.keep (some .r12))
                              (.cut [(11,-2),(21,1)]))
                            (.cut [(1,3),(3,-3),(15,1)]))
                          (.cut [(4,-1),(9,-1),(13,1)]))
                        (.split
                          (.split
                            (.split
                              (.split
                                (.cut [(16,-1),(17,1)])
                                (.split
                                  (.keep (some .r6))
                                  (.cut [(4,-1),(19,1)])))
                              (.cut [(1,3),(3,-3),(15,1)]))
                            (.cut [(9,-1),(13,1)]))
                          (.cut [(2,-2),(11,1)])))
                      (.cut [(1,-1),(3,1),(13,1)]))
                    (.cut [(1,-1),(3,1),(9,-1)]))
                  (.cut [(1,-1),(3,1),(4,-1)]))
                (.cut [(6,-1),(7,1)]))
              (.split
                (.split
                  (.cut [(1,2),(3,-2),(7,1)])
                  (.cut [(6,-1),(7,1)]))
                (.cut [(2,-2),(8,1)])))
            (.split
              (.split
                (.split
                  (.cut [(1,2),(3,-2),(6,-1)])
                  (.cut [(6,1),(7,-1)]))
                (.split
                  (.split
                    (.cut [(1,2),(3,-2),(6,-1)])
                    (.split
                      (.split
                        (.split
                          (.cut [(1,2),(3,-2),(9,-1)])
                          (.split
                            (.split
                              (.cut [(1,2),(3,-2),(13,1)])
                              (.split
                                (.split
                                  (.cut [(2,1),(4,-1),(6,1),(8,-1)])
                                  (.split
                                    (.split
                                      (.cut [(2,2),(4,-1),(5,1),(13,-1)])
                                      (.cut [(2,-1),(5,-2),(9,2),(11,-1)]))
                                    (.split
                                      (.split
                                        (.cut [(4,2),(6,-1),(11,-1)])
                                        (.split
                                          (.split
                                            (.cut [(9,1),(10,-1)])
                                            (.split
                                              (.split
                                                (.cut [(5,-3),(16,2)])
                                                (.split
                                                  (.cut [(9,-3),(16,2)])
                                                  (.split
                                                    (.cut [(9,-3),(18,2)])
                                                    (.split
                                                      (.keep (some .r4))
                                                      (.cut [(4,-2),(19,1)])))))
                                              (.cut [(1,-4),(3,5),(15,-1)])))
                                          (.cut [(9,-1),(13,1)])))
                                      (.cut [(2,-2),(11,1)]))))
                                (.cut [(1,-2),(13,1)])))
                            (.cut [(3,-2),(9,1)])))
                        (.cut [(1,2),(3,-2),(4,1)]))
                      (.cut [(1,-1),(7,1)])))
                  (.cut [(2,-2),(8,1)])))
              (.cut [(1,-2),(6,1)])))
          (.cut [(1,-1),(2,-1),(3,1)]))
        (.cut [(0,-2),(5,1)])))
    (.split
      (.split
        (.split
          (.split
            (.cut [(4,-2),(9,1)])
            (.split
              (.split
                (.split
                  (.split
                    (.split
                      (.split
                        (.split
                          (.split
                            (.split
                              (.split
                                (.keep (some .r8))
                                (.cut [(10,-2),(21,1)]))
                              (.cut [(1,3),(2,-3),(19,-1)]))
                            (.cut [(4,2),(6,-2),(11,1)]))
                          (.cut [(8,-2),(11,1)]))
                        (.cut [(1,-1),(2,1),(13,1)]))
                      (.cut [(3,-2),(4,-3),(9,2)]))
                    (.cut [(5,-1),(8,1)]))
                  (.cut [(1,-1),(2,1),(7,1)]))
                (.split
                  (.split
                    (.split
                      (.cut [(1,2),(2,-2),(8,1)])
                      (.cut [(5,-1),(8,1)]))
                    (.cut [(1,2),(2,-2),(7,-1)]))
                  (.cut [(2,-2),(8,1)])))
              (.cut [(1,-2),(6,1)])))
          (.cut [(1,-1),(2,1),(3,-1)]))
        (.split
          (.split
            (.cut [(1,-1),(2,1),(3,1)])
            (.split
              (.split
                (.cut [(4,-2),(9,1)])
                (.split
                  (.split
                    (.cut [(7,-2),(13,1)])
                    (.split
                      (.split
                        (.cut [(1,2),(2,-2),(7,1)])
                        (.split
                          (.split
                            (.cut [(1,2),(2,-2),(5,-1)])
                            (.split
                              (.split
                                (.cut [(1,2),(3,-1),(9,-1)])
                                (.split
                                  (.cut [(1,3),(3,-2),(9,-1)])
                                  (.split
                                    (.split
                                      (.cut [(1,1),(2,-2),(13,1)])
                                      (.split
                                        (.cut [(1,-2),(2,3),(13,-1)])
                                        (.split
                                          (.split
                                            (.cut [(1,-2),(11,1)])
                                            (.split
                                              (.cut [(5,-3),(11,2)])
                                              (.split
                                                (.split
                                                  (.cut [(1,2),(4,-1),(13,-1)])
                                                  (.split
                                                    (.cut [(4,-1),(5,2),(13,-1)])
                                                    (.split
                                                      (.cut [(4,1),(5,-2),(13,1)])
                                                      (.split
                                                        (.split
                                                          (.cut [(1,-1),(10,1)])
                                                          (.split
                                                            (.cut [(1,-2),(10,1)])
                                                            (.split
                                                              (.cut [(4,-3),(10,2)])
                                                              (.split
                                                                (.split
                                                                  (.cut [(1,-3),(16,1)])
                                                                  (.split
                                                                    (.cut [(4,-2),(16,1)])
                                                                    (.split
                                                                      (.cut [(4,-2),(16,1)])
                                                                      (.split
                                                                        (.cut [(4,-2),(16,1)])
                                                                        (.split
                                                                          (.cut [(4,-5),(16,2)])
                                                                          (.split
                                                                            (.keep (some .r2))
                                                                            (.cut [(2,-6),(21,1)])))))))
                                                                (.cut [(1,-4),(19,1)])))))
                                                        (.cut [(4,-1),(13,1)])))))
                                                (.cut [(2,-2),(11,1)]))))
                                          (.cut [(1,-2),(13,1)]))))
                                    (.cut [(3,-2),(9,1)]))))
                              (.cut [(1,-1),(8,1)])))
                          (.cut [(1,-1),(7,1)])))
                      (.cut [(2,-2),(8,1)])))
                  (.cut [(1,-2),(6,1)])))
              (.cut [(2,-1),(3,1)])))
          (.cut [(0,-2),(5,1)])))
      (.cut [(1,-1),(2,1)])))

private def initial (i : Fin 15) : ℕ := if i = 0 then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem checked : check certificate 2 initial = true := by decide +kernel

private def pick : Fin 15 → Fin 24 :=
  ![0,1,4,5,7,9,13,10,11,15,16,18,20,21,23]

/-- Every nontrivial identification of two non-generator labels made by
`slot` is witnessed by reversing a reduced word. -/
private theorem orbits : ∀ i,
    pick (slot i) = i ∨
    (∃ a b, pick (slot i) = generator a ∧ i = generator b) ∨
    (∀ j, rank24.paths (word i).reverse 0 j = if pick (slot i) = j then 1 else 0) := by
  decide +kernel

open scoped goldenRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Fin 24 → Matrix ι ι ℤ) (unit : R 0 = 1)
    (rule : ∀ v c, R v * R (generator c) =
      R (rank24.mate c v) +
        if rank24.height (rank24.mate c v) < rank24.height v then R v else 0)
    (sym : ∀ c, (R (generator c))ᵀ = R (generator c))
    (m : ι) (diag : ∀ c, R (generator c) m m = 0) (nn : ∀ i, 0 ≤ R i m m)

include unit rule sym diag in
private theorem diagonal (i : Fin 24) : R (pick (slot i)) m m = R i m m := by
  rcases orbits i with e | ⟨a,b,h,k⟩ | h
  · rw [e]
  · rw [h, k, diag, diag]
  have h' := Regular.gram_word R unit rule sym i 0
  change (R i)ᵀ * R 0 = ∑ j, (rank24.paths ((word i).reverse ++ []) 0 j : ℤ) • R j at h'
  have eq : (R i)ᵀ = R (pick (slot i)) := by
    simpa [unit, h, ite_smul] using h'
  rw [← eq, transpose_apply]

include unit rule sym in
private theorem expansion (x : Fin 15 → ℕ) (h : ∀ j, R j m m = (x (slot j) : ℤ)) (a b : Fin 24) :
    ((R a)ᵀ * R b) m m = (weighted (fun j => x (slot j)) ((word a).reverse ++ word b) 0 : ℤ) := by
  rw [Regular.gram_word R unit rule sym]
  simp only [Matrix.sum_apply, Matrix.smul_apply, h]
  simp only [weighted_eq, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_eq_mul _ _

include unit rule sym diag nn in
/-- Every minimum has one of the ten internal ends of Theorem 6.1.
The proof uses the positive weight vector only to exclude the other
loop-free vertex of the rank-ten action. No graph search or prior bound
on the module rank is needed. -/
theorem profile (d : ι → ℝ) (min : ∀ i, d m ≤ d i) (pos : 0 < d m)
    (weights : ∀ v, ∑ i, (R v i m : ℝ) * d i = φ ^ (word v).length * d m) :
    ∃ r : Model, ∀ i, R i m m = (r.profile i : ℤ) := by
  let F : Matrix (Fin 24) ι ℤ := Matrix.of fun v i => R v i m
  let x : Fin 15 → ℕ := fun i => (R (pick i) m m).toNat
  have eq (j : Fin 24) : R j m m = (x (slot j) : ℤ) := by
    unfold x
    rw [Int.toNat_of_nonneg (nn _), diagonal R unit rule sym m diag]
  have gram (a b : Fin 24) : (F * Fᵀ) a b =
      (weighted (fun j => x (slot j)) ((word a).reverse ++ word b) 0 : ℤ) :=
    expansion R unit rule sym m x eq a b
  have small (i : Fin 15) (hi : i.val < 2) : initial i = x i := by
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl
    · change 1 = (R 0 m m).toNat
      rw [unit, Matrix.one_apply_eq]
      rfl
    · change 0 = (R (generator s₁) m m).toNat
      rw [diag]
      rfl
  have le (i : Fin 15) : initial i ≤ x i := by
    by_cases h : i = 0
    · exact (small i (by subst i; decide)).le
    simp [initial, h]
  obtain ⟨_ | r, hr⟩ := sound F x gram certificate 2 initial checked le small
  · have he : (fun j => x (slot j)) = extraProfile := funext hr
    rw [he] at gram
    exact (not_extraProfile F gram d m min pos weights).elim
  · exact ⟨r, fun i => (eq i).trans (congrArg Nat.cast (hr i))⟩

end CatLib.MoritaClassification.Actions.Exhaustive
