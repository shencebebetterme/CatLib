/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:17:58 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Quotient

/-! # Changes of coordinates for cosimplicial groups

The category of tensor diagrams and the category of tuples may live in
different universes. No smallness condition on either category is necessary.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (A : CosimplicialObject GrpCat.{u}) (B : CosimplicialObject GrpCat.{v})

/-- A natural family of isomorphisms, allowing a change in universe. -/
structure GroupIso where
  app (I : SimplexCategory) : A.obj I ≃* B.obj I
  natural {I J : SimplexCategory} (f : I ⟶ J) (x : A.obj I) :
    B.map f (app I x) = app J (A.map f x)

namespace GroupIso
variable {A B} (e : GroupIso A B) {m n l : ℕ}

def symm : GroupIso B A where
  app I := (e.app I).symm
  natural f x := by
    apply (e.app _).injective
    rw [← e.natural, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

include e in
theorem commutative (h : GroupCommutativeTo n A) : GroupCommutativeTo n B := by
  intro I J f g p x y
  obtain ⟨a,rfl⟩ := (e.app I).surjective x
  obtain ⟨b,rfl⟩ := (e.app I).surjective y
  rw [e.natural, e.natural]
  exact (h f g p a b).map (e.app J)

theorem product_eq (is : List (Fin (m+2))) (x : A.obj ⦋m⦌) :
    product B is (e.app _ x) = e.app _ (product A is x) := by
  induction is with
  | nil => exact (map_one _).symm
  | cons i is ih =>
    change B.δ i (e.app _ x) * product B is (e.app _ x) = e.app _ (A.δ i x * product A is x)
    rw [ih, map_mul, CosimplicialObject.δ, e.natural]
    rfl

theorem cycle_iff (x : A.obj ⦋m⦌) : Cycle B (e.app _ x) ↔ Cycle A x := by
  rw [Cycle, e.product_eq, e.product_eq, (e.app _).injective.eq_iff, Cycle]

theorem gauge_iff (x y : A.obj ⦋m+1⦌) : Gauge B (e.app _ x) (e.app _ y) ↔ Gauge A x y := by
  unfold Gauge
  rw [(e.app _).surjective.exists]
  refine exists_congr fun c => ?_
  rw [e.product_eq, e.product_eq, ← map_mul, ← map_mul, (e.app _).injective.eq_iff]

variable (h : GroupCommutativeTo n A) (k : GroupCommutativeTo l B)
  (a : m ≤ n) (b : m ≤ l)

/-- Change the ambient group in the pointed orbit set. -/
def classes : Cohomology h a ≃ Cohomology k b :=
  Quotient.congr (Equiv.subtypeEquiv (e.app _).toEquiv fun x => (e.cycle_iff x).symm)
    fun x y => (e.gauge_iff x.val y.val).symm

@[simp] theorem classes_one : e.classes h k a b 1 = 1 :=
  congrArg (classOf k b) (Subtype.ext (map_one (e.app _)))

variable (p : m+1 ≤ n) (q : m+1 ≤ l)

def subgroup : cycles h p ≃* cycles k q where
  toEquiv := Equiv.subtypeEquiv (e.app _).toEquiv fun x => (e.cycle_iff x).symm
  map_mul' x y := Subtype.ext (map_mul (e.app _) x.val y.val)

/-- The group isomorphism in the subgroup range. -/
def quotient : CohomologyGroup h p ≃* CohomologyGroup k q where
  toEquiv := (groupEquiv h p).symm.trans
    ((e.classes h k (Nat.le_of_succ_le p) (Nat.le_of_succ_le q)).trans (groupEquiv k q))
  map_mul' x y := by
    induction x, y using Quotient.inductionOn₂ with | _ x y =>
    exact congrArg (fun c : cycles k q => (c : CohomologyGroup k q)) (map_mul (e.subgroup h k p q) x y)

end GroupIso

end CatLib.Cosimplicial
