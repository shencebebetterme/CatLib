/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:42:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SixKernel
public import CatLib.FusionCategory.Frobenius.TripleBound

/-! # Boundary detection on six marks in rank five

Write the marks as a through f. A large twist on the first or last
four leaves a two-dimensional kernel on those four. The short
diagonals across the omitted pair must then have rank at least two.
This forces minimal kernels for two adjacent omitted pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem six_rank (size : S.card = 6) : 6 ≤ finrank ℂ B := by
  by_contra! dim
  obtain ⟨a,b,c,d,e,f,ab,bc,cd,de,ef⟩ := six_marks size.ge
  have a₁ := ab.lt
  have b₁ := bc.lt
  have c₁ := cd.lt
  have d₁ := de.lt
  have e₁ := ef.lt
  have all (i : S) : i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e ∨ i = f := by
    have h : ({a,b,c,d,e,f} : Finset S) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Fintype.card_coe,size]
      repeat rw [Finset.card_insert_of_notMem (by simp; grind)]
      rfl
    simpa using (show i ∈ ({a,b,c,d,e,f} : Finset S) by rw [h]; simp)
  have fa : CyclicGap f a := .inr ⟨by grind,fun i => by have := all i; grind⟩
  have lef : ({e,f} : Set S)ᶜ = {a,b,c,d} := by ext i; have := all i; simp; grind
  have lab : ({a,b} : Set S)ᶜ = {c,d,e,f} := by ext i; have := all i; simp; grind
  have lbc : ({b,c} : Set S)ᶜ = {d,e,f,a} := by ext i; have := all i; simp; grind
  clear all
  have left (h : (¬ Thin (F a d)) ∨ (¬ Thin (F a c)) ∨ ¬ Thin (F b d)) :
      finrank ℂ (K ({e,f} : Set S)ᶜ) ≤ 2 := by
    have bound := w.four_kernel size.ge ab bc cd (h.imp_right (fun t => ⟨t,e,f,d₁,ef⟩))
    rw [lef]
    omega
  have right (h : (¬ Thin (F c f)) ∨ (¬ Thin (F c e)) ∨ ¬ Thin (F d f)) :
      finrank ℂ (K ({a,b} : Set S)ᶜ) ≤ 2 := by
    rw [lab]
    rcases h with h|h|h
    · have := w.four_kernel size.ge cd de ef (.inl h)
      omega
    · have ext : Extension n r f d c e a b :=
        extension_backward w.ok c₁ de ef (.inr b₁) ab
      have u : F f d (v f) ≠ 0 := by rw [w.rules.symm]; exact (w.short de ef).2
      have z : F f d (v d) ≠ 0 := by rw [w.rules.symm]; exact (w.short de ef).1
      have big := w.four_extended size.ge u z ext (by rwa [w.rules.symm e c])
        (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
      rw [show ({f,e,d,c} : Set S) = {c,d,e,f} by ext; simp; grind] at big
      omega
    have big := w.four_extended size.ge (w.short cd de).1 (w.short cd de).2
      (extension_right w.ok ab b₁ cd de e₁) h
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    omega
  have endSmall : finrank ℂ (K ({e,f} : Set S)ᶜ) ≤ 2 := by
    by_cases l : Thin (F a d)
    · by_cases u : Thin (F b d)
      · have first : finrank ℂ (K ({a,b} : Set S)ᶜ) ≤ 2 := by
          by_cases z : Thin (F c e)
          · exact right (.inl (w.obstruction ab bc cd de ef l u z))
          exact right (.inr (.inl z))
        have big := w.forced_rank (i := a) (j := c) (m := b) size.ge
          (.inl ⟨.inl ab,.inl bc⟩) de (by grind) first
        exact left (.inr (.inl big))
      exact left (.inr (.inr u))
    exact left (.inl l)
  have first : finrank ℂ (K ({b,a} : Set S)ᶜ) ≤ 2 := by
    rw [Set.pair_comm b a]
    apply right
    right; right
    rw [w.rules.symm d f]
    apply w.forced_rank (m := e) size.ge (.inr ⟨.inl de,.inl ef⟩) ab (by grind)
    rwa [Set.pair_comm f e]
  have other : finrank ℂ (K ({b,c} : Set S)ᶜ) ≤ 2 := by
    have large := w.forced_rank (i := e) (j := a) (m := f) size.ge
      (.inl ⟨.inl ef,fa⟩) bc (by grind) endSmall
    have big := w.four_extended size.ge (w.short de ef).1 (w.short de ef).2
      (extension_forward w.ok bc de ef (.inr (.inr ⟨a₁,c₁⟩))) large
      (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
    rw [lbc]
    omega
  rcases w.big_pair size.ge ef fa (.inl ab) (.inl bc) (.inl cd)
    (by grind) (by grind) (by grind) (by grind) with h|h <;> omega

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

/-- A semisimple coefficient system of rank strictly less than the number
of active marks satisfies ordered boundary detection from six marks on. -/
theorem boundary_below_marks {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d < S.card) : FaceDetection n r S d := by
  rcases size.eq_or_lt with eq|big
  · intro B _ dim ss
    apply joint_of_irreducible_bounded (fun f : OrderedFace n S => (f.cut r).subtype) B ss
    intro C _ irr sub b hb
    by_contra bad
    choose x hx using Chord.omitted C b ok (by omega) hb
    have w : Chord.WindowWitness C b x := ⟨hr,ok,by omega,irr,hb,bad,hx⟩
    have := w.six_rank eq.symm
    omega
  exact boundary_pairs hr ok big (by omega)

theorem boundary_pair_count {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 6 ≤ S.card) (rank : d + 1 < S.card + (S.card-4)/2) : FaceDetection n r S d := by
  rcases size.eq_or_lt with eq|big
  · exact boundary_below_marks hr ok size (by omega)
  exact boundary_pairs hr ok big rank

end CatLib.Frobenius.External
