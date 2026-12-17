/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 22:56:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MatchingChords

/-! # Propagating a primitive through incident intervals

If every triple of marks has a joint fixed space of codimension at
most one, an active interval determines the primitive equation on
each of its neighbors. Two active intervals sharing an endpoint
therefore suffice to extend a primitive across an omitted mark.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk.Cuts Disk.Intervals Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {n r : ℕ} {S : Finset ℕ}
local notation "P" => orderedMoving (n := n) r 1 S
open Module

namespace Chord
variable (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) [FiniteDimensional ℂ B]

def SmallTriple := ∀ T ⊆ S, T.card ≤ 3 →
    finrank ℂ B ≤ finrank ℂ (fixedOnMarks B T) + 1

variable (b : cocycles₁ B)

def Solves (x : B) (i j : S) := B.ρ (edge n r i j) x - x = b (edge n r i j)

omit [FiniteDimensional ℂ B] in
theorem global_of_edges (v : B) (h : ∀ i j : S, i < j → Solves B b v i j) :
    H1π B b = 0 := by
  have le : P ≤ (fixesNegative b v).map (orderedMoving (n := n) r 1 S).subtype := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,hi,j,hj,ij,rfl⟩
    let u : S := ⟨i,hi⟩
    let w : S := ⟨j,hj⟩
    exact ⟨edge n r u w,h u w ij,edge_val _ _ (show u < w from ij)⟩
  apply (H1π_eq_zero_iff b).mpr
  refine ⟨v,funext fun g => ?_⟩
  obtain ⟨x,hx,e⟩ := le g.property
  exact (show x = g from Subtype.ext e) ▸ hx

variable (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hb : ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype)
include ok size hb

omit [FiniteDimensional ℂ B] in
theorem local_edges (U : Finset ℕ) (lt : U.card < S.card) :
    ∃ v : B, ∀ i j : S, i < j → i.val ∈ U → j.val ∈ U → Solves B b v i j := by
  obtain ⟨f,h⟩ := exists_face (r := r) ok size U lt
  obtain ⟨v,hv⟩ := hb f
  refine ⟨v,fun i j ij hi hj => ?_⟩
  unfold Solves
  rw [edge,dite_eq_left ij]
  exact hv ⟨_,h _ hi hj⟩

theorem propagate (small : SmallTriple B) {i j k l : S} (ij : i < j) (kl : k < l)
    (touch : i = k ∨ i = l ∨ j = k ∨ j = l)
    (ne : B.ρ (edge n r i j) ≠ 1) {v : B} (sol : Solves B b v i j) : Solves B b v k l := by
  let U : Finset ℕ := {i.val,j.val,k.val,l.val}
  have sub : U ⊆ S := by
    intro m hm
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl|rfl|rfl <;> exact Subtype.property _
  have card : U.card ≤ 3 := by
    have aux (a c d : ℕ) : ({a,c,d} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    rcases touch with e|e|e|e
    · subst k; simpa [U,Finset.insert_comm] using aux i.val j.val l.val
    · subst l; simpa [U,Finset.insert_comm] using aux j.val k.val i.val
    · subst k; simpa [U] using aux i.val j.val l.val
    · subst l; simpa [U,Finset.insert_comm] using aux i.val k.val j.val
  let D := B.ρ (edge n r i j) - 1
  have le : fixedOnMarks B U ≤ LinearMap.ker D := by
    intro x hx
    change B.ρ (edge n r i j) x - x = 0
    rw [edge,dite_eq_left ij,sub_eq_zero]
    exact hx _ (by simp [U]) (by simp [U])
  have lt : LinearMap.ker D < ⊤ := by
    rw [lt_top_iff_ne_top,Ne,LinearMap.ker_eq_top]
    exact sub_ne_zero.mpr ne
  have d := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_top] at d
  have eq := Submodule.eq_of_le_of_finrank_le le (by have := small U sub card; omega)
  obtain ⟨w,hw⟩ := local_edges B b ok size hb U (by omega)
  have h : v-w ∈ fixedOnMarks B U := by
    rw [eq,LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (sol.trans (hw i j ij (by simp [U]) (by simp [U])).symm)
  have g : B.ρ (edge n r k l) (v-w) = v-w := by
    rw [edge,dite_eq_left kl]
    exact h _ (by simp [U]) (by simp [U])
  unfold Solves
  rw [← show B.ρ (edge n r k l) w - w = _ from hw k l kl (by simp [U]) (by simp [U])]
  rw [map_sub] at g
  rw [← sub_eq_zero,sub_sub_sub_comm,g,sub_self]

theorem matching_of_failure (small : SmallTriple B) (bad : H1π B b ≠ 0) :
    Matching (fun i j : S => B.ρ.toHomUnits (edge n r i j)) := by
  intro i j k l ij kl hi hk
  by_cases e : i = k ∧ j = l
  · exact .inl e
  by_cases d : i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l
  · exact .inr d
  exfalso
  obtain ⟨a,ha,ak,al⟩ : ∃ a : S, (a = i ∨ a = j) ∧ a ≠ k ∧ a ≠ l := by
    by_cases h : i ≠ k ∧ i ≠ l
    · exact ⟨i,.inl rfl,h⟩
    exact ⟨j,.inr rfl,by grind⟩
  obtain ⟨v,hv⟩ := local_edges B b ok size hb (S.erase a.val) (Finset.card_erase_lt_of_mem a.property)
  have away (p q : S) (pq : p < q) (p' : a ≠ p) (q' : a ≠ q) : Solves B b v p q :=
    hv p q pq (Finset.mem_erase.mpr ⟨fun e => p' (Subtype.ext e.symm),p.property⟩)
      (Finset.mem_erase.mpr ⟨fun e => q' (Subtype.ext e.symm),q.property⟩)
  have first : Solves B b v i j := propagate B b ok size hb small kl ij (by grind)
    (fun z => hk (Units.ext z)) (away k l kl ak al)
  apply bad
  apply global_of_edges B b v
  intro p q pq
  by_cases t : a ≠ p ∧ a ≠ q
  · exact away p q pq t.1 t.2
  exact propagate B b ok size hb small ij pq (by grind) (fun z => hi (Units.ext z)) first

end Chord

end CatLib.Frobenius.External
