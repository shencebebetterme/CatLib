/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:22:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NumberFieldBoundary

/-! # Regrouping inside and outside a fixed interval -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 420000


namespace Association

variable {n a b c d e i j : ℕ}
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
    {T : Intervals G n} {f : FreePair} {K : Subgroup G}

omit [T2Space G] in
theorem evaluate_mem {x y : G} (closed : IsClosed (K : Set G)) (u : x ∈ K) (v : y ∈ K)
    (f : FreePair) : evaluate x y f ∈ K := by
  refine (incl_dense _).induction_on f (closed.preimage (evaluate x y).continuous) ?_
  intro z
  rw [evaluate_incl]
  induction z using FreeGroup.induction_on with
  | one => rw [map_one]; exact K.one_mem
  | of j =>
    fin_cases j
    · change pairHom x y (FreeGroup.of 0) ∈ K; rwa [pairHom_first]
    change pairHom x y (FreeGroup.of 1) ∈ K; rwa [pairHom_second]
  | inv_of j e => rw [map_inv]; exact K.inv_mem e
  | mul x y h k => rw [map_mul]; exact K.mul_mem h k

omit [T2Space G] in
theorem split_mem (cl : IsClosed (K : Set G)) (ab : a ≤ b)
    (mem : ∀ i j, a ≤ i → i < j → j ≤ c → T.t i j ∈ K) : split T f a b c ∈ K := by
  induction c with
  | zero => exact K.one_mem
  | succ c ih =>
    by_cases h : b < c
    · rw [split_more h]
      exact K.mul_mem (evaluate_mem cl (mem a c le_rfl (by omega) (by omega))
        (mem b (c+1) ab (by omega) le_rfl) f) (ih fun i j u v w => mem i j u v (by omega))
    rw [split_short (by omega)]
    exact K.one_mem

theorem split_sibling (ja : j ≤ a) (bn : b ≤ n) :
    Commute (split T f 0 i j) (split T f 0 a b) :=
  (split_commute (Nat.zero_le i) fun _ _ _ v l =>
    (split_left (Nat.zero_le _) v (l.trans ja) bn).symm).symm

/-- Inserting the right endpoint of a surrounding interval only uses
moves outside the inner block. These moves commute with internal ones. -/
theorem Coherent.suffix (w : Coherent T f) (ia : i ≤ a) (ab : a ≤ b) (bj : b ≤ j)
    (jn : j ≤ n) (cl : IsClosed (K : Set G))
    (out : ∀ x y, x < y → y ≤ j → (x ≤ a ∨ b ≤ x) → (y ≤ a ∨ b ≤ y) → T.t x y ∈ K) :
    ∃ g ∈ K, Commute g (split T f i a b) ∧ split T f 0 i j = g * split T f 0 i b := by
  induction j, bj using Nat.le_induction with
  | base => exact ⟨1,K.one_mem,Commute.one_left _,(one_mul _).symm⟩
  | succ j bj ih =>
    obtain ⟨g,m,c,e⟩ := ih (by omega) (fun x y xy yj => out x y xy (by omega))
    rcases (show i ≤ j by omega).eq_or_lt with t|t
    · subst j
      exact ⟨g,m,c,by rw [w.more (by omega) le_rfl jn,w.empty_middle (by omega) (by omega) jn,one_mul,e]⟩
    refine ⟨rotation T f 0 i j (j+1) * g,K.mul_mem
      (evaluate_mem cl (out 0 j (by omega) (by omega) (by omega) (by omega))
        (out i _ (by omega) le_rfl (by omega) (by omega)) f) m,?_,?_⟩
    · exact Commute.mul_left (evaluate_commute (split_out (Nat.zero_le _) ia bj (by omega)).symm
        (split_out le_rfl ia (by omega) jn).symm f).symm c
    rw [split_more t,e,mul_assoc]

end Association

end CatLib.Frobenius.Growth
