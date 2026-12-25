/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:54:04 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Segments


/-! # The bilinear cup product on all cochains

Extend the first argument along the initial interval and the second
along the final interval, with one shared vertex.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (E : CosimplicialObject (AlgCat.{u} R)) {m n k a b c : ℕ}

/-- Multiplication with an explicitly identified output degree. -/
def cup (e : m+n=k) : E.obj ⦋m⦌ →ₗ[R] E.obj ⦋n⦌ →ₗ[R] E.obj ⦋k⦌ where
  toFun x := {
    toFun y := E.map (front e) x * E.map (back e) y
    map_add' y z := by rw [map_add, mul_add]
    map_smul' r y := by rw [RingHom.id_apply, map_smul, mul_smul_comm] }
  map_add' x y := by
    ext z
    exact (congrArg (· * E.map (back e) z) (map_add (E.map (front e)).hom x y)).trans (add_mul ..)
  map_smul' r x := by
    ext z
    exact (congrArg (· * E.map (back e) z) (map_smul (E.map (front e)).hom r x)).trans
      (smul_mul_assoc ..)

theorem cup_apply (e : m+n=k) (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    cup E e x y = E.map (front e) x * E.map (back e) y := rfl

theorem cup_assoc (ab : a+b=m) (bc : b+c=n) (mc : m+c=k) (an : a+n=k)
    (x : E.obj ⦋a⦌) (y : E.obj ⦋b⦌) (z : E.obj ⦋c⦌) :
    cup E mc (cup E ab x y) z = cup E an x (cup E bc y z) := by
  have h₁ : front ab ≫ front mc = front an := segment_comp _ _ _ _
  have h₂ : back ab ≫ front mc = front bc ≫ back an := by
    unfold front back
    rw [segment_comp, segment_comp]
    simp
  have h₃ : back bc ≫ back an = back mc := by
    unfold back
    rw [segment_comp]
    subst m
    rfl
  simp only [cup_apply, map_mul, ← AlgCat.comp_apply, ← E.map_comp, h₁, h₂, h₃, mul_assoc]

theorem cup_one (x : E.obj ⦋m⦌) : cup E (Nat.add_zero m) x 1 = x := by
  rw [cup_apply, map_one, mul_one, front, segment_zero, E.map_id, AlgCat.id_apply]

theorem one_cup (x : E.obj ⦋m⦌) : cup E (Nat.zero_add m) 1 x = x := by
  rw [cup_apply, map_one, one_mul, back, segment_zero, E.map_id, AlgCat.id_apply]

theorem cup_early (e : m+n=k) (l : (m+1)+n=k+1) (i : Fin (m+1))
    (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    E.δ (early e i) (cup E e x y) = cup E l (E.δ i.castSucc x) y := by
  rw [cup_apply, cup_apply, map_mul]
  simp only [CosimplicialObject.δ, ← AlgCat.comp_apply, ← E.map_comp,
    front_early e l, back_early e l]

theorem cup_late (e : m+n=k) (r : m+(n+1)=k+1) (i : Fin (n+1))
    (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    E.δ (late e i) (cup E e x y) = cup E r x (E.δ i.succ y) := by
  rw [cup_apply, cup_apply, map_mul]
  simp only [CosimplicialObject.δ, ← AlgCat.comp_apply, ← E.map_comp,
    front_late e r, back_late e r]

theorem cup_meet (l : (m+1)+n=k+1) (r : m+(n+1)=k+1)
    (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    cup E l (E.δ (Fin.last (m+1)) x) y = cup E r x (E.δ 0 y) := by
  simp only [cup_apply, CosimplicialObject.δ, ← AlgCat.comp_apply, ← E.map_comp,
    front_last l r, back_zero l r]

end CatLib.Cosimplicial.Tangent
