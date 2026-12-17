/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 11:12:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskLoops
public import CatLib.FusionCategory.Frobenius.DiskCentral

/-! # Internal braids commute with the two central loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid ColoredBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n m l j : ℕ}

theorem front_back (a : GroupOn n) (b : GroupOn m) :
    Commute (front n m a) (back n m b) := by
  refine commute_all _ _ (fun i => ?_) b
  symm
  refine commute_all _ _ (fun k => ?_) a
  rw [back_generator,front_generator]
  exact separated _ _ (by simp only [depth]; omega)

theorem last_inside (hm : m ≤ n) (i : Fin (n-1)) (hi : i.val+1 < m) :
    Commute (lastFull m n) (generator n i) := by
  obtain ⟨p,rfl⟩ : ∃ p, n = p+m := ⟨n-m,by omega⟩
  let k : Fin (m-1) := ⟨i.val,by omega⟩
  have h := (full_central (generator m k)).map (back p m)
  rw [back_generator] at h
  rw [lastFull_eq]
  exact h

theorem last_outside (hm : m ≤ n) (i : Fin (n-1)) (hi : m ≤ i.val) :
    Commute (lastFull m n) (generator n i) := by
  obtain ⟨p,rfl⟩ : ∃ p, n = p+m := ⟨n-m,by omega⟩
  rw [lastFull_eq]
  symm
  refine commute_all _ _ (fun k => ?_) _
  rw [back_generator]
  exact (separated _ _ (by simp only [depth]; omega)).symm

variable {I : Type} {a : Fin n → I} {b : Fin m → I} {d : Fin l → I} {e : Fin j → I}

theorem zero_inside {g : GroupOn (n+m+l+j)} (hg : g ∈ inside a b d e) :
    Commute (loopZero n m l j) g := by
  unfold loopZero
  rcases hg with ⟨x,hx,rfl⟩|⟨x,_,rfl⟩
  · apply Commute.map
    rcases hx with ⟨y,hy,rfl⟩|⟨y,_,rfl⟩
    · rcases hy with ⟨z,_,rfl⟩|⟨z,_,rfl⟩
      · refine commute_all _ ((front _ l).comp (front n m)) ?_ z
        intro i
        rw [MonoidHom.comp_apply,front_generator,front_generator]
        exact last_outside (by omega) _ (by simp)
      · refine commute_all _ ((front _ l).comp (back n m)) ?_ z
        intro i
        rw [MonoidHom.comp_apply,back_generator,front_generator]
        exact last_inside (by omega) _ (by simp only [depth]; omega)
    · refine commute_all _ (back _ l) ?_ y
      intro i
      rw [back_generator]
      exact last_inside (by omega) _ (by simp only [depth]; omega)
  · exact front_back _ _

theorem one_inside {g : GroupOn (n+m+l+j)} (hg : g ∈ inside a b d e) :
    Commute (loopOne n m l j) g := by
  unfold loopOne
  rcases hg with ⟨x,hx,rfl⟩|⟨x,_,rfl⟩
  · apply Commute.map
    rcases hx with ⟨y,_,rfl⟩|⟨y,_,rfl⟩
    · exact (full_central _).map _
    · exact front_back _ _
  · exact front_back _ _

end CatLib.Frobenius.Disk
