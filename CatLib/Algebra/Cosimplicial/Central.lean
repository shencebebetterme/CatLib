/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:33:46 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Shorter
public import CatLib.Algebra.Cosimplicial.Alternating
public import CatLib.Algebra.Cosimplicial.GaugeOne

/-! # The differential when the face images are central

The condition is imposed only in the target degree of the differential.
Consequently the double alternation cancels without imposing any
commutation relation on the source or on the intermediate group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {A : CosimplicialObject GrpCat.{u}} {m n : ℕ}

/-- Centrality of all individual face images. -/
def CentralFaces (A : CosimplicialObject GrpCat.{u}) (m : ℕ) : Prop :=
  ∀ (i : Fin (m+2)) (x : A.obj ⦋m⦌), A.δ i x ∈ Subgroup.center (A.obj ⦋m+1⦌)

theorem central_faces (h : GroupCommutativeTo n A) (d : m+1 ≤ cutoff n) :
    CentralFaces A m := by
  intro i x
  apply Subgroup.mem_center_iff.mpr
  intro y
  have p := GroupCommutativeTo.mixed h ((linked_face i (𝟙 _)).mono d) x y
  rw [A.map_id, GrpCat.id_apply] at p
  exact p.eq.symm

/-- The face regarded as a map into the center. -/
def toCenter (h : CentralFaces A m) (i : Fin (m+2)) :
    A.obj ⦋m⦌ →* Subgroup.center (A.obj ⦋m+1⦌) :=
  (A.δ i).hom.codRestrict _ (h i)

local instance {G : Type*} [Group G] : CommGroup (Subgroup.center G) :=
  Group.commGroupOfCenterEqTop Subgroup.center_eq_top

/-- The differential in the center. -/
def differential (h : CentralFaces A m) :
    A.obj ⦋m⦌ →* Subgroup.center (A.obj ⦋m+1⦌) where
  toFun x := alternating (fun i => toCenter h i x)
  map_one' := by simp [alternating]
  map_mul' x y := by
    simp only [alternating, map_mul, mul_zpow, Finset.prod_mul_distrib]

theorem differential_val (h : CentralFaces A m) (x : A.obj ⦋m⦌) :
    (differential h x).val = product A (evens m) x * (product A (odds m) x)⁻¹ := by
  change (Subgroup.center (A.obj ⦋m+1⦌)).subtype (alternating (fun i => toCenter h i x)) = _
  rw [alternating_eq, map_mul, map_inv, map_list_prod, map_list_prod, List.map_map, List.map_map]
  rfl

theorem cycle_iff (h : CentralFaces A m) (x : A.obj ⦋m⦌) :
    Cycle A x ↔ differential h x = 1 := by
  rw [← Subtype.val_inj, differential_val]
  exact mul_inv_eq_one.symm

/-- The coboundary of a cochain is a cocycle if the second differential lands in the center. -/
theorem cycle_boundary (h : CentralFaces A (m+1)) (x : A.obj ⦋m⦌) :
    Cycle A (product A (evens m) x * (product A (odds m) x)⁻¹) := by
  rw [cycle_iff h]
  unfold product
  rw [map_alternating]
  apply alternating_alternating (fun i j => toCenter h j (A.δ i x))
  intro i j e
  exact Subtype.ext (swap x i j e)

theorem gauge_cycle_of_central (h : CentralFaces A (m+1)) {a b : A.obj ⦋m+1⦌}
    (e : Cycle A a) (g : Gauge A a b) : Cycle A b := by
  obtain ⟨c,p⟩ := g
  have q := (cycle_iff h _).mp (cycle_boundary h c)
  rw [map_mul, map_inv, mul_inv_eq_one] at q
  have r := congrArg (differential h) p
  rw [map_mul, (cycle_iff h _).mp e, mul_one, map_mul, q] at r
  rw [cycle_iff h]
  exact mul_right_cancel (r.symm.trans (one_mul _).symm)

theorem related_cycle_of_central (h : CentralFaces A (m+1)) {a b : A.obj ⦋m+1⦌}
    (e : Cycle A a) (g : Related A a b) : Cycle A b := by
  obtain ⟨c,p⟩ := g
  have q := (cycle_iff h _).mp (cycle_boundary h c)
  rw [map_mul, map_inv, mul_inv_eq_one] at q
  have r := congrArg (differential h) p
  rw [map_mul, (cycle_iff h _).mp e, one_mul, map_mul, q] at r
  rw [cycle_iff h]
  exact mul_left_cancel (r.symm.trans (mul_one _).symm)

theorem product_commute (h : CentralFaces A m) (is : List (Fin (m+2)))
    (x : A.obj ⦋m⦌) (a : A.obj ⦋m+1⦌) : Commute (product A is x) a := by
  apply Commute.list_prod_left
  intro t ht
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact (Subgroup.mem_center_iff.mp (h i x) a).symm

theorem related_iff_gauge (h : CentralFaces A m) (a b : A.obj ⦋m+1⦌) :
    Related A a b ↔ Gauge A a b := by
  refine exists_congr fun c => ?_
  rw [(product_commute h (evens m) c a).eq, (product_commute h (odds m) c b).eq]

end CatLib.Cosimplicial
