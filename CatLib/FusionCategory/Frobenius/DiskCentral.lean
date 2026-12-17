/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:12:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FullTwist

/-! # Centrality of the full disk twist from the Artin presentation -/

@[expose] public section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ}

/-- Verify commutation on the standard generators. -/
theorem commute_all {H : Type*} [Group H] (a : H) (f : GroupOn n →* H)
    (h : ∀ i, Commute a (f (generator n i))) (g : GroupOn n) : Commute a (f g) := by
  have hg : g ∈ Subgroup.closure (Set.range (generator n)) := by
    rw [generator,PresentedGroup.closure_range_of]; trivial
  induction hg using Subgroup.closure_induction with
  | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact h i
  | one => rw [map_one]; exact Commute.one_right _
  | mul _ _ _ _ x y => rw [map_mul]; exact x.mul_right y
  | inv _ _ x => rw [map_inv]; exact x.inv_right

theorem separated (i j : Fin (n-1)) (h : i.val+1 < j.val) :
    Commute (generator n i) (generator n j) := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
    (x := FreeGroup.of i * FreeGroup.of j) (y := FreeGroup.of j * FreeGroup.of i)
    (Relation.distant i j h)
  simpa only [Commute,SemiconjBy,generator,PresentedGroup.of,map_mul] using e

theorem neighboring (i j : Fin (n-1)) (h : i.val+1 = j.val) :
    generator n i * generator n j * generator n i =
    generator n j * generator n i * generator n j := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
    (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)
    (Relation.adjacent i j h.symm)
  simpa only [generator,PresentedGroup.of,map_mul] using e

private abbrev endCross (n : ℕ) := generator (n+2) ⟨0,by omega⟩

private theorem far (g : GroupOn n) :
    Commute (endCross n) (addStrand (n+1) (addStrand n g)) := by
  apply commute_all _ ((addStrand _).comp (addStrand n)) _ g
  intro i
  simp only [MonoidHom.comp_apply,addStrand_generator]
  exact separated _ _ (by simp [shift])

private theorem adjacent_loop {H : Type*} [Group H] (x y z : H)
    (h : x*y*x = y*x*y) (e : Commute x z) : Commute (x*(y*z*y)*x) y := by
  calc
    _ = x*y*z*(y*x*y) := by simp only [mul_assoc]
    _ = x*y*z*(x*y*x) := by rw [h]
    _ = x*y*x*z*y*x := by simp only [mul_assoc]; rw [← mul_assoc z x,e.symm.eq,mul_assoc]
    _ = y*(x*(y*z*y)*x) := by rw [h]; simp only [mul_assoc]

theorem around_commutes (g : GroupOn n) : Commute (around n) (addStrand n g) := by
  induction n with
  | zero => rw [around]; exact Commute.one_left _
  | succ n ih =>
    refine commute_all _ (addStrand _) ?_ g
    rintro ⟨i,hi⟩
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        rw [around,around,map_mul,map_mul,addStrand_generator]
        exact adjacent_loop _ _ _ (neighboring _ _ rfl) (far _)
    | succ i =>
      let j : Fin (n-1) := ⟨i,by omega⟩
      have h := (ih (generator n j)).map (addStrand (n+1))
      have k := far (generator n j)
      rw [around]
      change Commute _ (addStrand _ (generator (n+1) (shift n j)))
      rw [← addStrand_generator]
      exact (k.mul_left h).mul_left k

private theorem first_loop {H : Type*} [Group H] (x a b : H)
    (h : Commute x b) (e : Commute (x*a*x) a) : Commute (b*a*(x*a*x)) x := by
  calc
    _ = b*(a*(x*a*x))*x := by simp only [mul_assoc]
    _ = b*((x*a*x)*a)*x := by rw [e.eq]
    _ = b*x*(a*x*a*x) := by simp only [mul_assoc]
    _ = x*(b*a*(x*a*x)) := by rw [h.symm.eq]; simp only [mul_assoc]

/-- Centrality holds in the braid group itself. -/
theorem full_central (g : GroupOn n) : Commute (fullTwist n) g := by
  induction n with
  | zero => rw [fullTwist]; exact Commute.one_left _
  | succ n ih =>
    refine commute_all _ (MonoidHom.id _) ?_ g
    rintro ⟨i,hi⟩
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        have h := around_commutes (around n)
        rw [around] at h
        rw [fullTwist,fullTwist,map_mul,around]
        exact first_loop _ _ _ (far _) h
    | succ i =>
      let j : Fin (n-1) := ⟨i,by omega⟩
      rw [MonoidHom.id_apply,fullTwist]
      change Commute _ (generator (n+1) (shift n j))
      rw [← addStrand_generator]
      exact ((ih (generator n j)).map (addStrand n)).mul_left (around_commutes _)

end CatLib.Frobenius.Disk
