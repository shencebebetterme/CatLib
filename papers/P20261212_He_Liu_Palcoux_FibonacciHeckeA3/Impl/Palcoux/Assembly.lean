/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Bottom
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Spectrum

/-! # Labeling the center by dimensions and twists

Only the four fourth-root labels and the last ten labels can have repeated
pairs of restriction type and twist. Their individual equivalences provide
the required tie breaking.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Palcoux.Modal
open scoped Classical goldenRatio
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Slot

def kind : Fin 29 → Kind :=
  ![0,1,2,3,4,5,5,5,5,6,7,6,7,6,7,8,9,8,9,10,10,10,10,10,10,10,10,10,10]

def fourth (j : Fin 29) : Fin 4 := ⟨(j.val-5)%4,by omega⟩
def tail (j : Fin 29) : Fin 10 := ⟨(j.val-19)%10,by omega⟩

theorem fourth_slot : ∀ j, kind j = 5 → (Fin.natAdd 5 (fourth j)).castLE (by decide) = j := by
  decide +kernel

theorem last_slot : ∀ j, kind j = 10 → Fin.natAdd 19 (tail j) = j := by
  decide +kernel

theorem unique : ∀ i j, kind i ≠ 5 → kind i ≠ 10 → kind i = kind j →
    twistExponent i = twistExponent j → i = j := by
  decide +kernel

theorem fifth : ∀ j, 4 < kind j → kind j ≠ 5 → kind j ≠ 10 →
    6 ≤ kind j ∧ kind j ≤ 9 ∧ ∃ a : Fin 5, twistExponent j = 12*a.val ∧
      (if kind j ≤ 7 then (if a=0 ∨ a=1 ∨ a=4 then 1 else 0)
      else (if a=2 ∨ a=3 then 1 else 0)) = (1 : ℕ) := by
  decide +kernel

theorem low : ∀ j, kind j ≤ 4 → twistExponent j = 0 := by decide +kernel

theorem key : ∀ j, scaledSKey j 0 = (K.x (kind j)-K.y (kind j),2*K.y (kind j)) := by
  decide +kernel

end Slot

variable {L : Type*} [Fintype L] (d : Modal L)

/-- The exterior census yields the precise ordered vacuum column and twist spectrum. -/
theorem assemble (z : ℂ) (prim : IsPrimitiveRoot z 60)
    (c : ∀ k : Kind, d.count k = ![1,1,1,1,1,4,3,3,2,2,10,0,0,0,0,0,0,0] k)
    (bi : ∃ e : Fin 4 ≃ ↥(d.fiber 5),
      ∀ i, d.t (e i) = z ^ twistExponent ((Fin.natAdd 5 i).castLE (by decide)))
    (ac : ∀ k : Kind, 6 ≤ k → k ≤ 9 → ∀ j : Fin 5,
      ((d.fiber k).filter fun i => d.t i = z^(12*j.val)).card =
      if k ≤ 7 then (if j=0 ∨ j=1 ∨ j=4 then 1 else 0) else (if j=2 ∨ j=3 then 1 else 0))
    (bot : ∃ e : Fin 10 ≃ ↥(d.fiber 10), ∀ i, d.t (e i) = z ^ twistExponent (Fin.natAdd 19 i)) :
    ∃ e : Fin 29 ≃ L, (∀ j, 60 * d.q (e j) = Modular.col 0 j) ∧
      (∀ j, d.t (e j) = z ^ twistExponent j) := by
  obtain ⟨b,hb⟩ := bi
  obtain ⟨u,hu⟩ := bot
  have pick (j : Fin 29) : ∃ i : L, d.kind i = Slot.kind j ∧ d.t i = z^twistExponent j ∧
      (Slot.kind j = 5 → i = (b (Slot.fourth j)).val) ∧
      (Slot.kind j = 10 → i = (u (Slot.tail j)).val) := by
    by_cases h : Slot.kind j = 5
    · refine ⟨b (Slot.fourth j),(d.fiber_iff _ _).mp ?_,?_,fun _ => rfl,?_⟩
      · rw [h]; exact (b _).property
      · rw [hb,Slot.fourth_slot _ h]
      · intro e; exact absurd (h.symm.trans e) (by decide)
    by_cases k : Slot.kind j = 10
    · refine ⟨u (Slot.tail j),(d.fiber_iff _ _).mp ?_,?_,fun e => (h e).elim,fun _ => rfl⟩
      · rw [k]; exact (u _).property
      · rw [hu,Slot.last_slot _ k]
    suffices ∃ i, d.kind i = Slot.kind j ∧ d.t i = z^twistExponent j by
      obtain ⟨i,x,y⟩ := this
      exact ⟨i,x,y,fun e => (h e).elim,fun e => (k e).elim⟩
    by_cases low : Slot.kind j ≤ 4
    · have size : (d.fiber (Slot.kind j)).card = 1 :=
        (c _).trans ((show ∀ k : Kind, k ≤ 4 →
          ![1,1,1,1,1,4,3,3,2,2,10,0,0,0,0,0,0,0] k = (1 : ℕ) by decide) _ low)
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (d.fiber (Slot.kind j)).card by omega)
      have eq := (d.fiber_iff _ _).mp hi
      exact ⟨i,eq,by rw [d.fixed_kind (by rwa [eq]),Slot.low _ low,pow_zero]⟩
    obtain ⟨lo,up,a,ea,hc⟩ := Slot.fifth j (lt_of_not_ge low) h k
    have one := (ac _ lo up a).trans hc
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.one_pos.trans_eq one.symm)
    obtain ⟨fi,ti⟩ := Finset.mem_filter.mp hi
    exact ⟨i,(d.fiber_iff _ _).mp fi,by rw [ea,ti]⟩
  choose f hf tf bf uf using pick
  have inject : Function.Injective f := by
    intro i j eq
    have same := (hf i).symm.trans ((congrArg d.kind eq).trans (hf j))
    by_cases h : Slot.kind i = 5
    · have h' := same.symm.trans h
      rw [bf i h,bf j h'] at eq
      have v := b.injective (Subtype.ext eq)
      exact (Slot.fourth_slot i h).symm.trans (by rw [v,Slot.fourth_slot j h'])
    by_cases k : Slot.kind i = 10
    · have k' := same.symm.trans k
      rw [uf i k,uf j k'] at eq
      have v := u.injective (Subtype.ext eq)
      exact (Slot.last_slot i k).symm.trans (by rw [v,Slot.last_slot j k'])
    have lt : ∀ i, twistExponent i < 60 := by decide
    exact Slot.unique i j h k same (prim.pow_inj (lt i) (lt j)
      ((tf i).symm.trans ((congrArg d.t eq).trans (tf j))))
  have card : Fintype.card (Fin 29) = Fintype.card L := by
    have eq := d.fiber_sum (fun _ => (1 : ℕ))
    norm_num [c,Fin.sum_univ_succ] at eq
    exact eq.symm
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inject,card⟩)
  refine ⟨e,fun j => ?_,tf⟩
  change 60 * d.q (f j) = (scaledS j 0 : ℂ)
  rw [d.q_eq,d.kx,d.ky,hf,scaledS,Slot.key]
  push_cast
  ring

end CatLib.MoritaClassification.Palcoux.Modal
