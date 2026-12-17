/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:12:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockPass
public import CatLib.FusionCategory.Frobenius.DiskActions

/-! # Braids between words written with different length expressions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory Limits ArtinBraid ColoredBraid Intervals
open BraidPadding (addStrand addStrand_generator)
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {I : Type*} [Fintype I] (F : I → C) {n m l : ℕ}

abbrev Family := ∀ N, GroupOn N

/-- The braid and its linear action, allowing a change of the expression
for the number of strands, as in associating or interchanging two words. -/
inductive Motion (u : Fin n → I) : {m : ℕ} → (v : Fin m → I) →
    Family → (word F u ⟶ word F v) → Prop where
  | mk {v : Fin n → I} {a : Family} (h : v ∘ endpointPerm n (a n) = u) :
      Motion u v a (block F u v (a n))

variable {F} {u : Fin n → I} {v : Fin m → I} {w : Fin l → I}
    {a b : Family} {f : word F u ⟶ word F v} {g : word F v ⟶ word F w}

theorem Motion.id (F : I → C) (u : Fin n → I) (a : Family) (ha : a n = 1) :
    Motion F u u a (𝟙 _) := by
  have eq : block F u u (a n) = 𝟙 _ := by simp [ha,block,move]
  rw [← eq]
  exact .mk (by simp [ha])

theorem Motion.comp (h : Motion F u v a f) (k : Motion F v w b g)
    (c : Family) (e : c n = b n * a n) : Motion F u w c (f ≫ g) := by
  cases h with
  | mk hu =>
    cases k with
    | mk hv =>
      rw [← block_mul _ _ _ _ _ _ hu,← e]
      apply Motion.mk
      rw [e,map_mul]
      exact (congrArg (· ∘ endpointPerm _ (a n)) hv).trans hu

theorem Motion.pad (h : Motion F u v a f) (x : I)
    (c : Family) (e : c (n+1) = addStrand _ (a n)) :
    Motion F (append u x) (append v x) c (f ▷ F x) := by
  cases h with
  | mk hu =>
    rw [← block_add,← e]
    exact .mk (by rw [e,match_add,hu])

theorem Motion.swap (F : I → C) (u : Fin n → I) (x y : I) :
    Motion F (append (append u x) y) (append (append u y) x) (fun N => strand N 0)
      ((α_ (word F u) (F x) (F y)).hom ≫ word F u ◁ (β_ (F x) (F y)).hom ≫
        (α_ (word F u) (F y) (F x)).inv) := by
  rw [← block_zero]
  have h : strand (n+2) 0 = generator (n+2) ⟨0,by omega⟩ := by
    rw [strand,dite_eq_left (by omega)]
  rw [← h]
  exact .mk (by rw [h]; exact swap_zero _ _ _)

theorem add_pass (i k : ℕ) (h : i+k < n) :
    addStrand n (pass (strand n) i k) = pass (strand (n+1)) (i+1) k := by
  induction k generalizing i with
  | zero => simp [pass]
  | succ k ih =>
    rw [pass,map_mul,ih _ (by omega),strand,dite_eq_left (by omega),addStrand_generator,pass,
      show strand (n+1) (i+1) = generator (n+1) ⟨i+1,by omega⟩ by rw [strand,dite_eq_left (by omega)]]
    rfl

theorem add_cross (i k j : ℕ) (h : i+k+j ≤ n) :
    addStrand n (cross (strand n) i k j) = cross (strand (n+1)) (i+1) k j := by
  induction j generalizing i with
  | zero => simp [cross]
  | succ j ih =>
    rw [cross,map_mul,add_pass _ _ (by omega),ih _ (by omega),cross]

end CatLib.Frobenius.Disk
