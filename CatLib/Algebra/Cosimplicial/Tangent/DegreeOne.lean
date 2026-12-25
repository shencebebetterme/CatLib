/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:59:24 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Shorter
public import CatLib.Algebra.Cosimplicial.Tangent.Graded


/-! # Skew-symmetry in degree one

The actual primitive of the symmetrized cup product is minus the
pointwise product in degree one.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)} (h : CommutativeTo 1 E)

theorem one_cycle_iff (x : E.obj ⦋1⦌) :
    x ∈ Z E 1 ↔ E.δ 0 x + E.δ 2 x = E.δ 1 x := by
  rw [LinearMap.mem_ker, d_one, sub_eq_zero]

theorem cup_first (x y : E.obj ⦋1⦌) :
    cup E (show 1+1=2 by rfl) x y = E.δ 2 x * E.δ 0 y := by
  have a : front (show 1+1=2 by rfl) = δ 2 := by decide
  have b : back (show 1+1=2 by rfl) = δ 0 := by decide
  rw [cup_apply, a, b]
  rfl

include h in
theorem symmetrized (x y : Z E 1) :
    d E 1 (-(x.val*y.val)) =
      cup E rfl x.val y.val + cup E rfl y.val x.val := by
  have e : Commute (E.δ 0 x.val) (E.δ 2 y.val) :=
    h _ _ linked_zero_two x.val y.val
  rw [map_neg, d_one, map_mul, map_mul, map_mul, ← (one_cycle_iff _).mp x.property,
    ← (one_cycle_iff _).mp y.property, cup_first, cup_first, add_mul, mul_add, mul_add, e.eq]
  abel

include h in
theorem skew (x y : H E 1) :
    cupH E rfl x y + cupH E rfl y x = 0 := by
  obtain ⟨x,rfl⟩ := cls_surjective E _ x
  obtain ⟨y,rfl⟩ := cls_surjective E _ y
  rw [cupH_cls, cupH_cls, ← map_add]
  exact (cls_succ E 1 _).mpr ⟨_, symmetrized h x y⟩

include h in
theorem commutator_closed (x y : Z E 1) : x.val*y.val - y.val*x.val ∈ Z E 1 := by
  rw [LinearMap.mem_ker, ← neg_neg (x.val*y.val), ← neg_neg (y.val*x.val), map_sub, map_neg,
    symmetrized h, map_neg, symmetrized h, add_comm (cup E rfl x.val y.val), sub_self]

include h in
theorem boundary_central (a : E.obj ⦋0⦌) (x : E.obj ⦋1⦌) : Commute (d E 0 a) x := by
  have e (i : Fin 2) : Commute (E.δ i a) x := by
    let f := σ (n := 0) 0
    have l : Linked 1 (f ≫ δ i) (𝟙 _) := by
      have k := (linked_face i (𝟙 _)).precomp f (𝟙 _)
      rwa [Category.id_comp] at k
    have k := h _ _ l (E.δ 0 a) x
    have p : δ (n := 0) 0 ≫ f = 𝟙 _ := by unfold f; decide
    change Commute (E.map (f ≫ δ i) (E.map (δ 0) a)) (E.map (𝟙 _) x) at k
    rw [← AlgCat.comp_apply, ← E.map_comp, ← Category.assoc, p, Category.id_comp, E.map_id,
      AlgCat.id_apply] at k
    exact k
  rw [d_zero]
  exact (e 0).sub_left (e 1)

end CatLib.Cosimplicial.Tangent
