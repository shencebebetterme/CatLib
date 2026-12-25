/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:26:33 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Cycles

/-! # Preservation by the even-left action in degree one

The action on one-cocycles needs only the cosimplicial identities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {A : CosimplicialObject GrpCat.{u}}

/-- Interchange the two omitted vertices. -/
theorem swap {m : ℕ} (c : A.obj ⦋m⦌) (i j : Fin (m+2)) (h : i ≤ j) :
    A.δ j.succ (A.δ i c) = A.δ i.castSucc (A.δ j c) :=
  DFunLike.congr_fun (congrArg GrpCat.Hom.hom (A.δ_comp_δ h)) c

/-- Apply one face to an element commuting with a map of a different degree. -/
theorem commute_double {m l : ℕ} (c : A.obj ⦋m⦌) (b : A.obj ⦋m+1⦌)
    (h : GroupCommutativeTo l A) (i : Fin (m+3)) (j : Fin (m+2)) (k : Fin (m+3))
    (e : Linked (cutoff l) (δ j ≫ δ i) (δ k)) :
    Commute (A.δ i (A.δ j c)) (A.δ k b) := by
  have a := GroupCommutativeTo.mixed h e c b
  rw [A.map_comp, GrpCat.comp_apply] at a
  exact a

theorem commute_doubles {m l : ℕ} (c : A.obj ⦋m⦌) (h : GroupCommutativeTo l A)
    (i : Fin (m+3)) (j : Fin (m+2)) (p : Fin (m+3)) (q : Fin (m+2))
    (e : Linked (cutoff l) (δ j ≫ δ i) (δ q ≫ δ p)) :
    Commute (A.δ i (A.δ j c)) (A.δ p (A.δ q c)) := by
  have a := h _ _ e c c
  rw [A.map_comp, A.map_comp, GrpCat.comp_apply, GrpCat.comp_apply] at a
  exact a

theorem gauge_one {a b : A.obj ⦋1⦌} (h : Cycle A a) (k : Gauge A a b) : Cycle A b := by
  obtain ⟨c,hc⟩ := k
  change A.δ (n := 0) 0 c * 1 * a = b * (A.δ 1 c * 1) at hc
  simp only [mul_one] at hc
  rw [(eq_mul_inv_iff_mul_eq.mpr hc.symm), cycle_one_iff]
  have e01 : A.δ 1 (A.δ 0 c) = A.δ 0 (A.δ 0 c) := swap c 0 0 le_rfl
  have e02 : A.δ 2 (A.δ 0 c) = A.δ 0 (A.δ 1 c) := swap c 0 1 (by decide)
  have e12 : A.δ 2 (A.δ 1 c) = A.δ 1 (A.δ 1 c) := swap c 1 1 le_rfl
  simp only [map_mul, map_inv, e01, e02, e12, mul_assoc, inv_mul_cancel_left,
    ← (cycle_one_iff A a).mp h]

end CatLib.Cosimplicial
