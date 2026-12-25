/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:24:31 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Parity

/-! # Cocycle subgroups and the two orbit relations

Davydov, [*Twisting of monoidal structures*](https://arxiv.org/abs/q-alg/9703001),
Proposition 2(2–3). The printed relation really is an equivalence relation
on the whole group. Preservation of the cocycle locus is separate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {m n : ℕ} {A : CosimplicialObject GrpCat.{u}}
  (h : GroupCommutativeTo n A) (d : m ≤ n)

include h d in
theorem product_mul (is : List (Fin (m+2))) (nd : is.Nodup)
    (p : ∀ i ∈ is, ∀ j ∈ is, i.val % 2 = j.val % 2) (x y : A.obj ⦋m⦌) :
    product A is (x*y) = product A is x * product A is y := by
  induction is with
  | nil => exact (one_mul _).symm
  | cons i is ih =>
    obtain ⟨hne,nd⟩ := List.nodup_cons.mp nd
    have k : Commute (A.δ i y) (product A is x) := by
      apply Commute.list_prod_right
      intro t ht
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
      exact face_commute h d (i := i) (j := j) (fun e => hne (e.symm ▸ hj))
        (p i (List.mem_cons_self ..) j (List.mem_cons_of_mem _ hj)) y x
    change A.δ i (x*y) * product A is (x*y) =
      A.δ i x * product A is x * (A.δ i y * product A is y)
    rw [map_mul, ih nd (fun _ e _ l => p _ (List.mem_cons_of_mem _ e) _ (List.mem_cons_of_mem _ l)),
      k.mul_mul_mul_comm]

/-- The even product homomorphism. -/
def evenHom : A.obj ⦋m⦌ →* A.obj ⦋m+1⦌ where
  toFun := product A (evens m)
  map_one' := product_one A _
  map_mul' := product_mul h d _ (nodup_evens _) (by
    intro i hi j hj
    rw [mem_evens.mp hi, mem_evens.mp hj])

/-- The odd product homomorphism. -/
def oddHom : A.obj ⦋m⦌ →* A.obj ⦋m+1⦌ where
  toFun := product A (odds m)
  map_one' := product_one A _
  map_mul' := product_mul h d _ (nodup_odds _) (by
    intro i hi j hj
    rw [mem_odds.mp hi, mem_odds.mp hj])

/-- Proposition 2(2). -/
def cycles : Subgroup (A.obj ⦋m⦌) := (evenHom h d).eqLocus (oddHom h d)

theorem mem_cycles (x : A.obj ⦋m⦌) : x ∈ cycles h d ↔ Cycle A x := Iff.rfl

theorem related_iff (x y : A.obj ⦋m+1⦌) :
    Related A x y ↔ Twisting.Gauge (oddHom h d) (evenHom h d) y x :=
  exists_congr fun _ => eq_comm

include h d in
/-- Proposition 2(3), the relation as written on the full group. -/
theorem related_equivalence : Equivalence (Related A (n := m)) where
  refl x := (related_iff h d x x).mpr ((Twisting.gauge_equivalence _ _).refl _)
  symm e := (related_iff h d _ _).mpr ((Twisting.gauge_equivalence _ _).symm
    ((related_iff h d _ _).mp e))
  trans e k := (related_iff h d _ _).mpr ((Twisting.gauge_equivalence _ _).trans
    ((related_iff h d _ _).mp k) ((related_iff h d _ _).mp e))

/-- Use the even product on the left and the odd product on the right. -/
def Gauge (A : CosimplicialObject GrpCat.{u}) (x y : A.obj ⦋m+1⦌) : Prop :=
  ∃ c, product A (evens m) c * x = y * product A (odds m) c

include h d in
theorem gauge_equivalence : Equivalence (Gauge A (m := m)) :=
  Twisting.gauge_equivalence (evenHom h d) (oddHom h d)

end CatLib.Cosimplicial
