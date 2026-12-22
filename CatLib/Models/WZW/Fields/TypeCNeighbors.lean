/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:14:22 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeCShort

/-! # Generation from either nonunit summand of the symplectic vector square -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open CategoryTheory DynkinType IntermediateField Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k)
local notation "T" => C n hn
local notation "V" => exterior hn hk 1
local notation "O" => Weight.vacuum (T) k
local notation "J" => Bool × Fin n
local notation "L" => Weight (T) k
local notation "Y" => exterior hn hk 2
local notation "Z" => Equiv.symm (dynkinCoordinates (T))
local notation "i₀" => (⟨0,by omega⟩ : Fin n)
local notation "i₁" => (⟨1,by omega⟩ : Fin n)

theorem short_ne : (Y) ≠ O := by
  intro h
  have e := congrArg (fun a : L => a.val i₁) h
  simp [Weight.vacuum,exterior,exteriorLabel] at e

/-- The second fundamental occurs on the diagonal at every label with
a nonzero finite short-root coordinate. -/
theorem short_diagonal (a : L) (i : Fin n) (p : i.val+1 < n) (h : a.val i ≠ 0) :
    mult (Y) a a ≠ 0 := by
  let j : Fin n := ⟨i.val+1,p⟩
  let u : Letters n := ⟨((false,i),(true,j)),by simp⟩
  have e : pairStep u = -(T).cartan i := by
    change -eps i + eps j = _
    rw [← eps_step hn i j rfl]
    abel
  refine (pair_orbit hn hk).diagonal a (short_ne hn hk) u ⟨i,e,rfl⟩ ?_
  rintro ⟨q,m,v⟩
  have z := congrFun (e.symm.trans m) i
  rw [Pi.neg_apply,Pi.neg_apply,cartan_diag] at z
  have eq : q = i := by
    simp only [cartan,CartanMatrix.C,Matrix.of_apply,Fin.ext_iff] at z ⊢
    split_ifs at z <;> omega
  exact h (eq ▸ v)

/-- Only the vacuum, the second fundamental and twice the vector
can contribute to the diagonal at the vector. -/
theorem vector_neighbors (a : L) (h : mult a (V) (V) ≠ 0) (ne : a ≠ O) :
    a = (Y) ∨ a.degree = (V).degree + (V).degree := by
  rw [mult_comm,mult_ne,vector_verlinde] at h
  split at h
  · rename_i p
    obtain ⟨⟨s,j⟩,e⟩ := p
    have d := vector_degree hn hk (i₀) rfl
    rw [d] at e
    cases s
    · change eps (i₀) = a.degree + -eps j at e
      have low : j.val ≤ 1 := by
        by_contra! b
        let i : Fin n := ⟨j.val-1,by omega⟩
        have m := congrFun e i
        simp only [eps,Pi.neg_apply,Pi.add_apply,Weight.degree,Fin.ext_iff,i] at m
        split_ifs at m <;> omega
      rcases (by omega : j.val = 0 ∨ j.val = 1) with p|p
      · right
        rw [d]
        have u : j = i₀ := Fin.ext p
        rw [u] at e
        exact (eq_add_neg_iff_add_eq.mp e).symm
      left
      apply Weight.degree_injective
      ext i
      have m := congrFun e i
      simp only [eps,Pi.neg_apply,Pi.add_apply,Weight.degree,Fin.ext_iff,p,exterior,
        exteriorLabel] at m ⊢
      split_ifs at m ⊢ <;> first | contradiction | omega
    · change eps (i₀) = a.degree + eps j at e
      have m := congrFun e j
      simp only [eps,Pi.add_apply,Weight.degree,Fin.ext_iff] at m
      have p : j.val = 0 := by split_ifs at m <;> omega
      have u : j = i₀ := Fin.ext p
      rw [u] at e
      exact (ne (Weight.degree_injective ((right_eq_add.mp e).trans
        (by ext i; simp [Weight.degree,Weight.vacuum])))).elim
  · contradiction

theorem vector_diagonal {S : L → Prop} (s : FusionClosed S) (p : S (Y)) :
    Diagonal S (V) := by
  intro a h
  by_cases e : a = O
  · exact e.symm ▸ s.vacuum
  rcases vector_neighbors hn hk a h e with rfl|u
  · exact p
  have d : (Y).degree = eps (i₀) + eps (i₁) := by
    ext i
    simp only [exterior,Weight.degree,exteriorLabel,eps,Pi.add_apply,Fin.ext_iff]
    split_ifs <;> first | contradiction | omega
  let j : Letters n := ⟨((true,i₀),(false,i₁)),by simp⟩
  by_cases q : a = (Y)
  · exact q.symm ▸ p
  refine s.mul ((pair_orbit hn hk).shift (short_ne hn hk) q j ?_) p p
  rw [u,d,vector_degree hn hk (i₀) rfl]
  change eps (i₀) + eps (i₀) = eps (i₀) + eps (i₁) + (eps (i₀) + -eps (i₁))
  abel

include hk in
theorem vector_of_neighbor {S : L → Prop} (s : FusionClosed S) (a : L) (p : S a)
    (h : mult a (V) (V) ≠ 0) (ne : a ≠ O) : Diagonal S (V) := by
  apply vector_diagonal hn hk s
  rcases vector_neighbors hn hk a h ne with rfl|e
  · exact p
  apply s.diagonal p
  apply short_diagonal hn hk a (i₀) (by simp; omega)
  have m := congrFun e (i₀)
  simp [Weight.degree,exterior,exteriorLabel] at m
  omega

end CatLib.WZW.TypeC
