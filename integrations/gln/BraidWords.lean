/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:42:46 +08:00
-/
import AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.GrothendieckTeichmuller.Part01
import CatLib.FusionCategory.Frobenius.ArithmeticSquare

/-! # Braid generator conventions in the Galois action

The tensor convention adds a strand at index zero. Reading generators
in reverse order identifies the recursive words for loops and full
twists with the words used for the profinite braid action.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} {P R : Type} [Group P] [Group R]

def letter (n i : ℕ) : GroupOn n :=
  if h : i < n-1 then generator n ⟨n-2-i,by omega⟩ else 1

theorem letter_of_lt {i : ℕ} (h : i < n-1) :
    letter n i = generator n ⟨n-2-i,by omega⟩ := dite_eq_left h

theorem letter_rev (i : Fin (n-1)) : letter n (n-2-i.val) = generator n i := by
  rw [letter_of_lt (by omega)]
  congr 1
  exact Fin.ext (by dsimp; omega)

theorem letter_add {i : ℕ} (h : i < n-1) :
    addStrand n (letter n i) = letter (n+1) i := by
  rw [letter_of_lt h,addStrand_generator,letter_of_lt (by omega)]
  congr 1
  exact Fin.ext (by simp only [shift]; omega)

theorem letters (f : GroupOn n →* P) :
    SatisfiesBraidRelations (n-1) (fun i => f (letter n i)) := by
  constructor
  · intro i hi
    let a : Fin (n-1) := ⟨n-2-(i+1),by omega⟩
    let b : Fin (n-1) := ⟨n-2-i,by omega⟩
    have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
      (x := FreeGroup.of a * FreeGroup.of b * FreeGroup.of a)
      (y := FreeGroup.of b * FreeGroup.of a * FreeGroup.of b)
      (Relation.adjacent a b (by simp only [a,b]; omega))
    simp only [letter_of_lt hi,letter_of_lt (show i < n-1 by omega)]
    simpa only [a,b,generator,PresentedGroup.of,map_mul] using congrArg f e.symm
  intro i j h hj
  let a : Fin (n-1) := ⟨n-2-j,by omega⟩
  let b : Fin (n-1) := ⟨n-2-i,by omega⟩
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
    (x := FreeGroup.of a * FreeGroup.of b) (y := FreeGroup.of b * FreeGroup.of a)
    (Relation.distant a b (by simp only [a,b]; omega))
  simp only [letter_of_lt hj,letter_of_lt (show i < n-1 by omega)]
  simpa only [a,b,generator,PresentedGroup.of,map_mul,Commute,SemiconjBy] using congrArg f e.symm

theorem present (s : ℕ → P) (h : SatisfiesBraidRelations (n-1) s) :
    ∃ u : GroupOn n →* P, ∀ i < n-1, u (letter n i) = s i := by
  let g := fun i : Fin (n-1) => s (n-2-i.val)
  have far (i j : Fin (n-1)) (e : i.val+1 < j.val) : g i * g j = g j * g i :=
    (h.2 (n-2-j.val) (n-2-i.val) (by omega) (by omega)).symm.eq
  have near (i j : Fin (n-1)) (e : j.val = i.val+1) :
      g i * g j * g i = g j * g i * g j := by
    have a := h.1 (n-2-j.val) (by omega)
    rw [show n-2-j.val+1 = n-2-i.val by omega] at a
    exact a.symm
  refine ⟨ArtinBraid.lift g far near,fun i hi => ?_⟩
  rw [letter_of_lt hi,lift_generator]
  dsimp only [g]
  rw [show n-2-(n-2-i) = i by omega]

theorem map_yy (u : P →* R) {s : ℕ → P} {t : ℕ → R} (h : ∀ i < n, u (s i) = t i)
    (i : ℕ) (hi : i ≤ n) : u (yy s i) = yy t i := by
  induction i with
  | zero => rw [yy,yy,map_one]
  | succ i ih => rw [yy,yy,map_mul,map_mul,h i (by omega),ih (by omega)]

theorem map_om (u : P →* R) {s : ℕ → P} {t : ℕ → R} (h : ∀ i < n, u (s i) = t i)
    (i : ℕ) (hi : i ≤ n+1) : u (om s i) = om t i := by
  induction i with
  | zero => rw [om,om,map_one]
  | succ i ih => rw [om,om,map_mul,ih (by omega),map_yy u h i (by omega)]

theorem around_word (n : ℕ) : around n = yy (letter (n+1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [around,yy,ih,map_yy _ (fun i (hi : i < n+1-1) => letter_add hi) n (by omega),
      letter_of_lt (by omega)]
    simp

theorem full_word (n : ℕ) : fullTwist n = om (letter n) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fullTwist,ih,around_word,om,map_om _ (fun i (hi : i < n-1) => letter_add hi)
      n (by omega)]

theorem disk_word {x : GroupOn n} (h : DiskTwist x) :
    ∃ (k : ℕ) (a : GroupOn n), k ≤ n ∧ x = a * om (letter n) k * a⁻¹ := by
  induction h with
  | full n => exact ⟨n,1,le_rfl,by rw [full_word,one_mul,inv_one,mul_one]⟩
  | @add n b _ ih =>
    obtain ⟨k,a,le,rfl⟩ := ih
    refine ⟨k,addStrand n a,by omega,?_⟩
    rw [map_mul,map_mul,map_inv,map_om _ (fun i (hi : i < n-1) => letter_add hi) k (by omega)]
  | conjugate _ b ih =>
    obtain ⟨k,a,le,rfl⟩ := ih
    exact ⟨k,b*a,le,by group⟩

theorem letter_square (n i : ℕ) : endpointPerm n (letter n i ^ 2) = 1 := by
  unfold letter
  split
  · rw [map_pow,endpointPerm,lift_generator,pow_two]
    exact (AdjacentRelations.transposition_relations n).square _ (by omega)
  rw [one_pow,map_one]

theorem yy_pure (n i : ℕ) : endpointPerm n (yy (letter n) i) = 1 := by
  induction i with
  | zero => rw [yy,map_one]
  | succ i ih => rw [yy,map_mul,map_mul,ih,mul_one,← map_mul,← pow_two,letter_square]

end CatLib.Frobenius.Gln.Braids
