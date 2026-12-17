/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 02:13:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RankThreeCentralizer

/-! # Short diagonals on one side of a regular chord

All chords avoiding a regular chord A commute with one another.
A short diagonal about an interior vertex can therefore be moved
only by a crossing with that vertex as endpoint. Three such vertices
on the same side would require three independent directions modulo
scalars inside the centralizer of A.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate
open Module Reflection
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V

structure Regular [FiniteDimensional ℂ V] (A : End ℂ V) : Prop where
  small : cent A ≤ 3
  abelian : ∀ X Y, Commute X A → Commute Y A → Commute X Y

variable {A X Y B C : End ℂ V}

section
variable [FiniteDimensional ℂ V]

/-- If X does not commute with A, then any nonscalar in their common
centralizer generates it together with the identity. -/
theorem Regular.transfer (reg : Regular A) (xa : ¬ Commute X A)
    (ba : Commute B A) (ca : Commute C A) (bx : Commute B X) (cx : Commute C X)
    (ns : ¬ Scalar B) (by' : Commute B Y) : Commute C Y := by
  by_contra cy
  let L := central A ⊓ central X
  let K := L ⊓ central Y
  have one : (1 : M) ≠ 0 := by
    intro e
    exact ns ⟨0,by rw [zero_smul]; exact (mul_one B).symm.trans (by rw [e,mul_zero])⟩
  have low : Submodule.span ℂ {(1 : M)} < K := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)) ?_
    · exact ⟨⟨central_iff.mpr (Commute.one_left _),central_iff.mpr (Commute.one_left _)⟩,
        central_iff.mpr (Commute.one_left _)⟩
    intro e
    have m : B ∈ K := ⟨⟨central_iff.mpr ba,central_iff.mpr bx⟩,central_iff.mpr by'⟩
    rw [← e,Submodule.mem_span_singleton] at m
    exact ns ⟨_,m.choose_spec.symm⟩
  have mid : K < L := lt_of_le_of_ne inf_le_left (fun e => cy
    (central_iff.mp ((show L ≤ central Y from inf_eq_left.mp e)
      ⟨central_iff.mpr ca,central_iff.mpr cx⟩)))
  have high : L < central A := lt_of_le_of_ne inf_le_left (fun e => xa
    (central_iff.mp ((show central A ≤ central X from inf_eq_left.mp e)
      (central_iff.mpr (Commute.refl _)))).symm)
  have l := Submodule.finrank_lt_finrank_of_lt low
  rw [finrank_span_singleton one] at l
  have := Submodule.finrank_lt_finrank_of_lt mid
  have := Submodule.finrank_lt_finrank_of_lt high
  have : finrank ℂ (central A) ≤ 3 := reg.small
  omega

end

namespace Chords

def Cross (i j a b : ℕ) := (i < a ∧ a < j ∧ j < b) ∨ (a < i ∧ i < b ∧ b < j)
def Proper (n i j : ℕ) := i+2 ≤ j ∧ j ≤ n ∧ j-i < n

/-- In a polygon with more than six vertices only short diagonals
are required to be nonscalar. -/
def Required (n i j : ℕ) (diameters : Prop := True) :=
  Proper n i j ∧ ((n = 5 ∧ diameters) ∨ j = i+2 ∨ j-i = n-1)

structure Diagram (n : ℕ) (D : ℕ → ℕ → End ℂ V) (diameters : Prop := True) : Prop where
  cross : ∀ i j a b, i ≤ j → j ≤ n → a ≤ b → b ≤ n →
    ¬ Commute (D i j) (D a b) → Cross i j a b
  moves : ∀ i j, Required n i j diameters → ∃ a b, a ≤ b ∧ b ≤ n ∧ ¬ Commute (D i j) (D a b)

def left (n k : ℕ) := if k = 0 then 1 else if k = n then 0 else k-1
def right (n k : ℕ) := if k = 0 then n else if k = n then n-1 else k+1

variable {n i j : ℕ} {D : ℕ → ℕ → End ℂ V}
    {diameters : Prop} (d : Diagram n D diameters) (big : 5 ≤ n) (a : Proper n i j)
local notation "S" => (fun k => D (left n k) (right n k))

theorem short_proper (hn : 5 ≤ n) {k : ℕ} (hk : k ≤ n) : Proper n (left n k) (right n k) := by
  unfold Proper left right
  split_ifs <;> omega

theorem short_required (hn : 5 ≤ n) {k : ℕ} (hk : k ≤ n) :
    Required n (left n k) (right n k) diameters := by
  refine ⟨short_proper hn hk,?_⟩
  unfold left right
  split_ifs <;> omega

include d in
theorem Diagram.nonscalar {s t : ℕ} (h : Required n s t diameters) : ¬ Scalar (D s t) := by
  obtain ⟨u,v,_,_,ne⟩ := d.moves s t h
  rintro ⟨z,e⟩
  exact ne (e.symm ▸ (Commute.one_left (D u v)).smul_left z)

include d big in
theorem Diagram.endpoint {k s t : ℕ} (hk : k ≤ n) (st : s ≤ t) (tn : t ≤ n)
    (h : ¬ Commute (S k) (D s t)) : s = k ∨ t = k := by
  obtain ⟨l,r,_⟩ := short_proper big hk
  have e := d.cross _ _ _ _ (by omega : left n k ≤ right n k) r st tn h
  unfold Cross left right at e
  split_ifs at e <;> omega

include d big a in
theorem Diagram.short_comm {k : ℕ} (hk : k ≤ n) (ki : k ≠ i) (kj : k ≠ j) :
    Commute (S k) (D i j) := by
  obtain ⟨ij,jn,_⟩ := a
  by_contra ne
  have := d.endpoint big hk (by omega) jn ne
  omega

variable [FiniteDimensional ℂ V] (reg : Regular (D i j))

include d reg big a in
theorem Diagram.short_end : ¬ Commute (S i) (D i j) := by
  intro h
  obtain ⟨ij,jn,_⟩ := a
  have hn : i ≤ n := by omega
  obtain ⟨u,v,uv,vn,ne⟩ := d.moves _ _ (short_required big hn)
  have endpt := d.endpoint big hn uv vn ne
  apply ne
  apply reg.abelian _ _ h
  by_contra bad
  have := d.cross _ _ _ _ (by omega) jn uv vn (fun t => bad t.symm)
  unfold Cross at this
  omega

/-- Label the two open sides by the strict interval and its complement. -/
def Same (i j k l : ℕ) := (i < k ∧ k < j) ↔ (i < l ∧ l < j)
def Interior (n i j k : ℕ) := k ≤ n ∧ k ≠ i ∧ k ≠ j

include d big a reg in
theorem Diagram.separate_short {k l : ℕ} (hk : Interior n i j k) (hl : Interior n i j l)
    (side : Same i j k l) (ne : k ≠ l) :
    ∃ Y, Commute (S l) Y ∧ ¬ Commute (S k) Y := by
  obtain ⟨u,v,uv,vn,move⟩ := d.moves _ _ (short_required big hk.1)
  refine ⟨D u v,?_,move⟩
  by_contra bad
  have first := d.endpoint big hk.1 uv vn move
  have second := d.endpoint big hl.1 uv vn bad
  have kA := d.short_comm big a hk.1 hk.2.1 hk.2.2
  apply move
  apply reg.abelian _ _ kA
  by_contra ha
  have cross := d.cross u v i j uv vn (by have := a.1; omega) a.2.1 ha
  unfold Cross at cross
  unfold Same at side
  omega

include d big a reg in
theorem Diagram.hits {k l : ℕ} (hk : Interior n i j k) (hl : Interior n i j l)
    (side : Same i j k l) (ne : k ≠ l) {Z : End ℂ V} (move : ¬ Commute Z (D i j))
    (fixed : Commute (S l) Z) : ¬ Commute (S k) Z := by
  intro h
  obtain ⟨Y,f,g⟩ := d.separate_short big a reg hk hl side ne
  exact g (reg.transfer move (d.short_comm big a hl.1 hl.2.1 hl.2.2)
    (d.short_comm big a hk.1 hk.2.1 hk.2.2) fixed h (d.nonscalar (short_required big hl.1)) f)

include d big a reg in
theorem Diagram.no_three {k l m : ℕ} (hk : Interior n i j k) (hl : Interior n i j l)
    (hm : Interior n i j m) (kl : k ≠ l) (km : k ≠ m) (lm : l ≠ m)
    (s : Same i j k l) (t : Same i j k m) : False := by
  obtain ⟨u,v,uv,vn,move⟩ := d.moves _ _ (short_required big hk.1)
  have active : ¬ Commute (D u v) (D i j) :=
    fun h => move (reg.abelian _ _ (d.short_comm big a hk.1 hk.2.1 hk.2.2) h)
  have fixed (w) (hw : Interior n i j w) (kw : k ≠ w) (same : Same i j k w) :
      Commute (S w) (D u v) := by
    by_contra bad
    have first := d.endpoint big hk.1 uv vn move
    have second := d.endpoint big hw.1 uv vn bad
    have cross := d.cross u v i j uv vn (by have := a.1; omega) a.2.1 active
    unfold Cross at cross
    unfold Same at same
    omega
  exact d.hits big a reg hl hm (s.symm.trans t) lm active (fixed m hm km t) (fixed l hl kl s)

include d big a reg in
theorem Diagram.balanced : n = 5 ∧ j = i + 3 := by
  have ai := a.1
  have aj := a.2.1
  have inside : j ≤ i + 3 := by
    by_contra e
    apply d.no_three big a reg (k := i+1) (l := i+2) (m := i+3) <;>
      (first | omega | unfold Interior; omega | unfold Same; omega)
  have outside : n - j + i ≤ 2 := by
    by_contra e
    by_cases h : 3 ≤ i
    · apply d.no_three big a reg (k := 0) (l := 1) (m := 2) <;>
        (first | omega | unfold Interior; omega | unfold Same; omega)
    by_cases h' : i = 2
    · apply d.no_three big a reg (k := 0) (l := 1) (m := n) <;>
        (first | omega | unfold Interior; omega | unfold Same; omega)
    by_cases h'' : i = 1
    · apply d.no_three big a reg (k := 0) (l := n-1) (m := n) <;>
        (first | omega | unfold Interior; omega | unfold Same; omega)
    apply d.no_three big a reg (k := n-2) (l := n-1) (m := n) <;>
      (first | omega | unfold Interior; omega | unfold Same; omega)
  omega

end Chords
end CatLib.Frobenius.RankOneUpdate
