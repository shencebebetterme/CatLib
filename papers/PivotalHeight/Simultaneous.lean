module

public import papers.PivotalHeight.Hierarchy
public import CatLib.GroupTheory.SimultaneousHeights
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Theorem B, simultaneous realization and infinitely many examples

Start from a nonpivotal model. Its marked group can be arbitrary.
For a finite family of heights first equalize the central products with
that group, then use the rank and marked-group formulas in Theorem C.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight

open CategoryTheory BalancedCover
set_option backward.isDefEq.respectTransparency false

/-- The rank, height and marked-group conclusions of Theorem C used here. -/
def Realization : Prop :=
  ∀ (M : Model) (Γ : Type) [Group Γ] [Finite Γ] (c : Γ), c ^ 2 = 1 → (∀ g, Commute c g) →
    ∃ E : Model, E.rank = Nat.card Γ * M.rank ∧
      E.height = min M.height (twoHeight (Abelianization.of c)) ∧
      ∃ e : E.marked ≃* M.marked × Γ, e E.z = (M.z,c)

/-- Theorem B. A finite family of prescribed heights, possibly including
infinity, occurs with one rank and one ordinary universal grading group. -/
theorem simultaneous (hC : Realization) (S : Finset ℕ∞) :
    ∃ (n : ℕ) (H : Type) (_ : Group H) (_ : Finite H),
      ∀ r ∈ S, ∃ E : Model, E.height = r ∧ E.rank = n ∧ Nonempty (E.group ≃* H) := by
  obtain ⟨M,ht⟩ := nonpivotal
  obtain ⟨k,H,g,fin,common⟩ := HeightWitness.simultaneous M.z (signDegree_sq M.C)
    (signDegree_commute M.C) (fun i : S => i.val)
  refine ⟨k * M.rank, H, g, fin, ?_⟩
  intro r hr
  obtain ⟨W,hk,π,surj,ker⟩ := common ⟨r,hr⟩
  obtain ⟨E,rank,height,e,he⟩ := hC M W.Γ W.c W.sq W.central
  refine ⟨E, ?_, rank.trans (congrArg (· * M.rank) hk),
    ⟨gradingEquivOfSurjection E.C e π surj (by rw [he]; exact ker)⟩⟩
  rw [height, ht, W.height, min_eq_right le_top]

private theorem positive_rank (M : Model) : 0 < M.rank := by
  let : Nonempty (SimpleClass M.C) := ⟨fusionUnitClass ℂ⟩
  exact Nat.card_pos

/-- For each height a full arithmetic progression of positive ranks occurs. -/
theorem rank_multiples (hC : Realization) (r : ℕ∞) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, ∃ E : Model, E.height = r ∧ E.rank = (n+1) * k := by
  obtain ⟨M,ht⟩ := nonpivotal
  let W := HeightWitness.ofHeight r
  refine ⟨Nat.card W.Γ * M.rank, Nat.mul_pos Nat.card_pos (positive_rank M), ?_⟩
  intro n
  let V := W.inflate (Multiplicative (ZMod (n+1)))
  obtain ⟨E,rank,height,_⟩ := hC M V.Γ V.c V.sq V.central
  refine ⟨E, by rw [height,ht,V.height,min_eq_right le_top], ?_⟩
  rw [rank]
  change Nat.card (W.Γ × Multiplicative (ZMod (n+1))) * M.rank = _
  rw [Nat.card_prod, show Nat.card (Multiplicative (ZMod (n+1))) = n+1 by simp]
  ac_rfl

/-- Examples of arbitrarily large rank at each prescribed height. -/
theorem unbounded (hC : Realization) (r : ℕ∞) (n : ℕ) :
    ∃ E : Model, E.height = r ∧ n < E.rank := by
  obtain ⟨k,hk,all⟩ := rank_multiples hC r
  obtain ⟨E,h,rk⟩ := all n
  exact ⟨E,h,rk.symm ▸ lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_mul_of_pos_right _ hk)⟩

/-- Theorem B. Infinitely many pairwise inequivalent examples occur at
every height. Even equivalences of the underlying categories are excluded. -/
theorem infinitely_many (hC : Realization) (r : ℕ∞) :
    ∃ E : ℕ → Model, (∀ i, (E i).height = r) ∧
      Pairwise (fun i j => ¬ Nonempty ((E i).C ≌ (E j).C)) := by
  obtain ⟨k,hk,all⟩ := rank_multiples hC r
  choose E ht rk using all
  refine ⟨E, ht, ?_⟩
  rintro i j ne ⟨f⟩
  have h : (E i).rank = (E j).rank := Nat.card_congr (SimpleClass.equivOfEquivalence f)
  rw [rk,rk] at h
  exact ne (Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hk h))

end CatLib.PivotalHeight
