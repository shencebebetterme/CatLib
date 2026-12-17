/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:35:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MotionProduct

/-! # Moving all gaps away from two specified cuts

Collapse the two open arcs between the cuts using their point motions.
Besides the full twist, only the chord joining the cuts and one chord
joining the two open arcs are needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Motion
open ArtinBraid OrderedCover
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I : Type*} {n : ℕ} {w : Fin n → I}
local notation "F" => Fin (n+1)
local notation "last" => Fin.last n
local notation "T" => chord w

def Away (x y p : F) : Prop := p ≠ x ∧ p ≠ y

abbrev Remote (x y : F) :=
  {a : F × F // Gap a.1 a.2 ∧ Away x y a.1 ∧ Away x y a.2}

def Between (x y p : F) : Prop := x < p ∧ p < y

def Outside (x y p : F) : Prop := p < x ∨ y < p

theorem chord_same (w : Fin n → I) (i : F) : chord w i i = 1 := by
  apply Subtype.ext
  rw [val w le_rfl]
  apply Subtype.ext
  rw [Hexagon.loop_val le_rfl (Nat.le_of_lt_succ i.isLt),Nat.sub_self]
  rfl

private theorem near {H : Subgroup (Pure w)}
    {i j : F} (e : i.val+1 = j.val) : T i j ∈ H := by
  have le : i ≤ j := by omega
  have eq : T i j = 1 := by
    apply Subtype.ext
    rw [val w le]
    apply Subtype.ext
    rw [Hexagon.loop_val (Fin.le_def.mp le) (Nat.le_of_lt_succ j.isLt),
      show j.val-i.val = 1 by omega,Disk.Intervals.twist_one]
    rfl
  rw [eq]
  exact H.one_mem

variable {x y : Fin (n+1)} {H : Subgroup (Pure w)}
    (moves : ∀ p q, Gap p q → Away x y p → Away x y q → moving w p q ≤ H)

private def Linked (H : Subgroup (Pure w)) (p q : F) :=
  ∀ t, T t p ∈ H ↔ T t q ∈ H

include moves in
private theorem link {p q : F} (g : Gap p q) (p' : Away x y p) (q' : Away x y q) :
    Linked H p q := by
  intro t
  have h := moves p q g p' q' (member w t)
  unfold step at h
  exact ⟨fun a => by simpa using H.mul_mem (H.inv_mem h) a,
    fun b => by simpa using H.mul_mem h b⟩

include moves in
private theorem segment {i j : F} (a : i ≤ j)
    (pass : ∀ p, i ≤ p → p ≤ j → Away x y p) : Linked H i j := by
  induction dist : j.val-i.val using Nat.strong_induction_on generalizing i with
  | h d ih =>
    by_cases eq : i = j
    · subst j; exact fun _ => Iff.rfl
    let k : F := ⟨i.val+1,by omega⟩
    have e : k.val = i.val+1 := rfl
    have b := link moves (gap_next e) (pass i le_rfl a) (pass k (by omega) (by omega))
    have c := ih _ (by omega) (i := k) (by omega) (fun p hp => pass p (by omega)) rfl
    exact fun t => (b t).trans (c t)

include moves in
private theorem middle {i j : F} (hi : Between x y i) (hj : Between x y j) : Linked H i j := by
  unfold Between at hi hj
  rcases le_total i j with e|e
  · exact segment moves e (by unfold Away; intros; omega)
  exact fun t => (segment moves e (by unfold Away; intros; omega) t).symm

include moves in
private theorem outer (xy : x < y) {i j : F} (hi : Outside x y i) (hj : Outside x y j) :
    Linked H i j := by
  have across (a b : F) (ha : a < x) (hb : y < b) : Linked H a b := by
    have l := segment moves (show 0 ≤ a from Fin.zero_le _) (by unfold Away; intros; omega)
    have r := segment moves (show b ≤ last from Fin.le_last _) (by unfold Away; intros; omega)
    have g : Gap (Fin.last n) 0 := gap_last rfl rfl (by omega)
    have z : (0 : F).val = 0 := rfl
    have e : (Fin.last n).val = n := rfl
    have c := link moves g (by unfold Away; omega) (by unfold Away; omega)
    exact fun t => ((l t).symm.trans (c t).symm).trans (r t).symm
  rcases hi with hi|hi <;> rcases hj with hj|hj
  · rcases le_total i j with e|e
    · exact segment moves e (by unfold Away; intros; omega)
    exact fun t => (segment moves e (by unfold Away; intros; omega) t).symm
  · exact across i j hi hj
  · exact fun t => (across j i hj hi t).symm
  rcases le_total i j with e|e
  · exact segment moves e (by unfold Away; intros; omega)
  exact fun t => (segment moves e (by unfold Away; intros; omega) t).symm

include moves in
private theorem ends (xy : x < y) (c : T 0 last ∈ H) {i : F} (hi : Away x y i) :
    T x i ∈ H ∧ T y i ∈ H := by
  have z : (0 : F).val = 0 := rfl
  have e : (Fin.last n).val = n := rfl
  unfold Away at hi
  by_cases b : Between x y i
  · have a := b
    unfold Between at a
    let j : F := ⟨x.val+1,by omega⟩
    let k : F := ⟨y.val-1,by omega⟩
    have hj : j.val = x.val+1 := rfl
    have hk : k.val = y.val-1 := rfl
    refine ⟨(middle moves b (show Between x y j by unfold Between; omega) x).mpr
      (near rfl), (middle moves b (show Between x y k by unfold Between; omega) y).mpr ?_⟩
    rw [swap]
    exact near (by omega)
  have a : Outside x y i := by unfold Between at b; unfold Outside; omega
  constructor
  · by_cases h : x = 0
    · subst x
      exact (outer moves xy a (show Outside 0 y last by unfold Outside at a ⊢; omega) 0).mpr c
    let j : F := ⟨x.val-1,by omega⟩
    have hj : j.val = x.val-1 := rfl
    apply (outer moves xy a (show Outside x y j by unfold Outside; omega) x).mpr
    rw [swap]
    exact near (by omega)
  by_cases h : y = last
  · subst y
    apply (outer moves xy a (show Outside x last 0 by unfold Outside at a ⊢; omega) last).mpr
    rwa [swap]
  let j : F := ⟨y.val+1,by omega⟩
  have hj : j.val = y.val+1 := rfl
  exact (outer moves xy a (show Outside x y j by unfold Outside; omega) y).mpr (near rfl)

include moves in
theorem generate_away (xy : x < y) (c : T 0 last ∈ H) (d : T x y ∈ H)
    (other : ∀ i j, Between x y i → Outside x y j → T i j ∈ H) : ⊤ ≤ H := by
  have endpoint (a b : F) (ha : a = x ∨ a = y) : T a b ∈ H := by
    by_cases h : Away x y b
    · rcases ha with rfl|rfl
      · exact (ends moves xy c h).1
      exact (ends moves xy c h).2
    have hb : b = x ∨ b = y := by unfold Away at h; tauto
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | exact d | rw [chord_same]; exact H.one_mem | rwa [swap]
  apply generated
  intro i j _
  by_cases hi : i = x ∨ i = y
  · exact endpoint _ _ hi
  by_cases hj : j = x ∨ j = y
  · rw [swap]; exact endpoint _ _ hj
  have a : Between x y i ∨ Outside x y i := by unfold Between Outside; omega
  have b : Between x y j ∨ Outside x y j := by unfold Between Outside; omega
  rcases a with a|a <;> rcases b with b|b
  · apply (middle moves a b i).mp
    rw [chord_same]; exact H.one_mem
  · exact other i j a b
  · rw [swap]; exact other j i b a
  apply (outer moves xy a b i).mp
  rw [chord_same]; exact H.one_mem

theorem cover_pair (w : Fin n → I) (xy : x < y) :
    ∃ u v : F, (Between x y u ∧ Outside x y v ∨ u = v) ∧
      Subgroup.closure ({chord w 0 last,chord w x y,chord w u v} : Set (Pure w)) ⊔
        (⨆ a : Remote x y, moving w a.val.1 a.val.2) = ⊤ := by
  obtain ⟨u,v,good,prop⟩ : ∃ u v : F, (Between x y u ∧ Outside x y v ∨ u = v) ∧
      (∀ i j, Between x y i → Outside x y j → Between x y u ∧ Outside x y v) := by
    by_cases h : ∃ i j, Between x y i ∧ Outside x y j
    · obtain ⟨i,j,p⟩ := h
      exact ⟨i,j,.inl p,fun _ _ _ _ => p⟩
    exact ⟨x,x,.inr rfl,fun i j a b => (h ⟨i,j,a,b⟩).elim⟩
  let H := Subgroup.closure ({chord w 0 last,chord w x y,chord w u v} : Set (Pure w)) ⊔
    (⨆ a : Remote x y, moving w a.val.1 a.val.2)
  have moves : ∀ p q, Gap p q → Away x y p → Away x y q → moving w p q ≤ H :=
    fun p q g hp hq => le_sup_of_le_right
      (le_iSup (fun a : Remote x y => moving w a.val.1 a.val.2) ⟨(p,q),g,hp,hq⟩)
  refine ⟨u,v,good,top_unique (generate_away moves xy
    (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp)))
    (Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))) ?_)⟩
  intro i j a b
  obtain ⟨l,r⟩ := prop i j a b
  apply (outer moves xy b r i).mpr
  rw [swap]
  apply (middle moves a l v).mpr
  rw [swap]
  exact Subgroup.mem_sup_left (Subgroup.subset_closure (by simp))

end CatLib.Frobenius.External.Motion
