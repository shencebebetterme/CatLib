/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:37:18 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Quotient

/-! # Naturality of face products and cohomology

The two cosimplicial groups need not have the same commutation bound.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {A : CosimplicialObject GrpCat.{u}} {B : CosimplicialObject GrpCat.{u}}
    {m n l : ℕ} (f : A ⟶ B)

theorem map_product (is : List (Fin (m+2))) (a : A.obj ⦋m⦌) :
    f.app _ (product A is a) = product B is (f.app _ a) := by
  induction is with
  | nil => exact map_one _
  | cons i is ih =>
    change f.app _ (A.δ i a * product A is a) = B.δ i (f.app _ a) * product B is (f.app _ a)
    rw [map_mul, ih, ← GrpCat.comp_apply, CosimplicialObject.δ, f.naturality, GrpCat.comp_apply]
    rfl

theorem map_cycle {a : A.obj ⦋m⦌} (e : Cycle A a) : Cycle B (f.app _ a) := by
  rw [Cycle, ← map_product, ← map_product, e]

theorem map_cycle_iff (h : Function.Injective (f.app ⦋m+1⦌)) (a : A.obj ⦋m⦌) :
    Cycle B (f.app _ a) ↔ Cycle A a := by
  rw [Cycle, ← map_product, ← map_product, h.eq_iff, Cycle]

theorem map_related {a b : A.obj ⦋m+1⦌} (e : Related A a b) :
    Related B (f.app _ a) (f.app _ b) := by
  obtain ⟨c,h⟩ := e
  exact ⟨f.app _ c, by rw [← map_product, ← map_product, ← map_mul, ← map_mul, h]⟩

theorem map_gauge {a b : A.obj ⦋m+1⦌} (e : Gauge A a b) :
    Gauge B (f.app _ a) (f.app _ b) := by
  obtain ⟨c,h⟩ := e
  exact ⟨f.app _ c, by rw [← map_product, ← map_product, ← map_mul, ← map_mul, h]⟩

variable (ha : GroupCommutativeTo n A) (hb : GroupCommutativeTo l B)
  (da : m ≤ n) (db : m ≤ l)

/-- The map induced on the pointed sets, including the last degree. -/
def classMap : Cohomology ha da → Cohomology hb db :=
  Quotient.map (fun a => ⟨f.app _ a.val, map_cycle f a.property⟩) fun _ _ => map_gauge f

@[simp] theorem classMap_apply (a : Cocycles A (m+1)) :
    classMap f ha hb da db (classOf ha da a) =
      classOf hb db ⟨f.app _ a.val, map_cycle f a.property⟩ := rfl

@[simp] theorem classMap_one : classMap f ha hb da db 1 = 1 := by
  exact congrArg (classOf hb db) (Subtype.ext (map_one _))

theorem classMap_id : classMap (𝟙 A) ha ha da da = id := by
  funext x
  obtain ⟨a,rfl⟩ := classOf_surjective ha da x
  rfl

theorem classMap_comp {D : CosimplicialObject GrpCat.{u}} (g : B ⟶ D) {p : ℕ}
    (hd : GroupCommutativeTo p D) (dd : m ≤ p) :
    classMap (f ≫ g) ha hd da dd = classMap g hb hd db dd ∘ classMap f ha hb da db := by
  funext x
  obtain ⟨a,rfl⟩ := classOf_surjective ha da x
  rfl

variable (ta : m+1 ≤ n) (tb : m+1 ≤ l)

/-- Restriction to the cocycle subgroup. -/
def cycleMap : cycles ha ta →* cycles hb tb :=
  ((f.app _).hom.comp (cycles ha ta).subtype).codRestrict (cycles hb tb)
    (fun a => map_cycle f a.property)

theorem cycleMap_boundary (x : A.obj ⦋m⦌) :
    cycleMap f ha hb ta tb (boundary ha ta x) = boundary hb tb (f.app _ x) := by
  apply Subtype.ext
  change f.app _ (boundary ha ta x).val = _
  rw [boundary_apply, boundary_apply, map_mul, map_inv, map_product, map_product]

/-- The induced map on cohomology is multiplicative through the subgroup range. -/
def groupMap : CohomologyGroup ha ta →* CohomologyGroup hb tb :=
  QuotientGroup.map _ _ (cycleMap f ha hb ta tb) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f.app _ x, (cycleMap_boundary f ha hb ta tb x).symm⟩)

theorem groupMap_eq (x : Cohomology ha (Nat.le_of_succ_le ta)) :
    groupMap f ha hb ta tb (groupEquiv ha ta x) = groupEquiv hb tb
      (classMap f ha hb (Nat.le_of_succ_le ta) (Nat.le_of_succ_le tb) x) := by
  obtain ⟨a,rfl⟩ := classOf_surjective ha _ x
  rfl

end CatLib.Cosimplicial
