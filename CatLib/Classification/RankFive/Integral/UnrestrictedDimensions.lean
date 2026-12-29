/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:38:59 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Branching

/-! # Rank-five dimension profiles without a braiding

For the integral case of S. Palcoux, *Grothendieck rings of complex fusion
categories: rank 5*, §8, pp. 16–17, start with the class equation alone.
The four nonunit dimensions need not be assumed to divide the total.
Search ordered squares and use the ten product equations to discard
impossible decompositions. Six additional profiles survive this test.
-/

@[expose] public section
namespace CatLib.RankFive.Integral

def extraProfiles : List Profile :=
  [⟨1,1,3,4⟩, ⟨1,2,3,5⟩, ⟨1,4,4,6⟩, ⟨1,1,6,9⟩, ⟨1,5,7,8⟩, ⟨1,2,9,15⟩]

private def interval (a m s : ℕ) : List ℕ :=
  List.range' a ((s / m).sqrt + 1 - a)

private theorem mem_interval {a b m s : ℕ} (h : a ≤ b) (pos : 0 < m) (bound : b^2*m ≤ s) :
    b ∈ interval a m s := by
  have le := Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le pos).mpr bound)
  exact List.mem_range'.mpr ⟨b-a,by omega,by omega⟩

private def impossible (p : Profile) : Bool :=
  flips.all fun u =>
    if p.a = p.dims u.a ∧ p.b = p.dims u.b ∧ p.c = p.dims u.c ∧ p.d = p.dims u.d then
      (solve p u).isEmpty
    else true

private def check (D : ℕ) : Bool :=
  (interval 1 4 (D-1)).all fun a =>
  (interval a 3 (D-1-a^2)).all fun b =>
  (interval b 2 (D-1-a^2-b^2)).all fun c =>
  let d := (D-1-a^2-b^2-c^2).sqrt
  let p := Profile.mk a b c d
  d^2 != D-1-a^2-b^2-c^2 || candidates.contains p || extraProfiles.contains p || impossible p

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 7000 in
private theorem checked : candidateTotals.all check = true := by decide +kernel

theorem possible_profile_of_solve {p : Profile} {u : Flip} {x : Cube}
    (ha : 0 < p.a) (ab : p.a ≤ p.b) (bc : p.b ≤ p.c) (cd : p.c ≤ p.d)
    (total : p.total ∈ candidateTotals) (hu : u ∈ flips)
    (dual : ∀ i, p.dims (u.atLabel i) = p.dims i) (hx : x ∈ solve p u) :
    p ∈ candidates ∨ p ∈ extraProfiles := by
  have a := Nat.pow_le_pow_left ab 2
  have b := Nat.pow_le_pow_left bc 2
  have c := Nat.pow_le_pow_left cd 2
  have eq : p.total-1-p.a^2-p.b^2-p.c^2 = p.d^2 := by unfold Profile.total; omega
  have sq : (p.d^2).sqrt = p.d := by rw [sq,Nat.sqrt_eq]
  have test := List.all_eq_true.mp checked p.total total
  unfold check at test
  have t := List.all_eq_true.mp test p.a (mem_interval ha (by decide) (by unfold Profile.total; omega))
  have v := List.all_eq_true.mp t p.b (mem_interval ab (by decide) (by unfold Profile.total; omega))
  have w := List.all_eq_true.mp v p.c (mem_interval bc (by decide) (by unfold Profile.total; omega))
  simp only [eq,sq,bne_self_eq_false,Bool.false_or,Bool.or_eq_true,List.contains_iff_mem] at w
  rcases w with yes|no
  · exact yes
  · have z := List.all_eq_true.mp no u hu
    have ok : p.a = p.dims u.a ∧ p.b = p.dims u.b ∧ p.c = p.dims u.c ∧ p.d = p.dims u.d :=
      ⟨(dual 1).symm,(dual 2).symm,(dual 3).symm,(dual 4).symm⟩
    rw [ite_eq_left ok,List.isEmpty_iff] at z
    exact (List.eq_nil_iff_forall_not_mem.mp z x hx).elim

end CatLib.RankFive.Integral
