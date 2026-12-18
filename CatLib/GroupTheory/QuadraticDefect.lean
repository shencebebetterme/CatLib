/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:24:57 +08:00
-/
module

public import CatLib.GroupTheory.PointedPicard
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp

/-! # The defect of a bilinear isometry of a metric group -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k G : Type*} [Field k] [CommGroup G] [Fintype G]
  (q : quadraticForms G kˣ)
local notation "b" => bilinear q
set_option maxHeartbeats 520000

theorem bilinear_equiv (nd : Function.Injective (bilinear q)) (f : G → G)
    (h : ∀ x y, b (f x) (f y) = b x y) :
    ∃ e : G ≃* G, ∀ x, e x = f x := by
  have inj : Function.Injective f := by
    intro x y eq
    apply nd
    exact MonoidHom.ext fun z => by rw [← h x,← h y,eq]
  have bij := Finite.injective_iff_bijective.mp inj
  refine ⟨{ Equiv.ofBijective f bij with map_mul' := ?_ },fun _ => rfl⟩
  intro x y
  change f (x*y) = f x * f y
  apply nd
  apply MonoidHom.ext
  intro z
  obtain ⟨t,rfl⟩ := bij.2 z
  rw [h,map_mul,map_mul,MonoidHom.mul_apply,MonoidHom.mul_apply,h,h]

private theorem sum_character (χ : G →* kˣ) (ne : χ ≠ 1) :
    ∑ x, (χ x : k) = 0 := by
  obtain ⟨y,hy⟩ : ∃ y, χ y ≠ 1 := by
    by_contra! h
    exact ne (MonoidHom.ext h)
  have eq : (χ y : k) * ∑ x, (χ x : k) = ∑ x, (χ x : k) := by
    rw [Finset.mul_sum]
    simpa only [Equiv.coe_mulLeft,map_mul,Units.val_mul] using
      Equiv.sum_comp (Equiv.mulLeft y) (fun x => (χ x : k))
  by_contra h
  exact hy (Units.ext ((mul_eq_right₀ h).mp eq))

omit [Fintype G] in
private theorem div_ne {α β : G →* kˣ} (h : α ≠ β) : α / β ≠ 1 := by
  intro e
  apply h
  exact MonoidHom.ext fun x => div_eq_one.mp (congrArg (fun y : G →* kˣ => y x) e)

private theorem correlation (χ : G →* kˣ) (v : G) :
    ∑ x, (χ x : k) * (q.val x : k) / (q.val (v*x) : k) =
      (∑ x, ((χ / b v) x : k)) / (q.val v : k) := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [q_mul,MonoidHom.div_apply,div_eq_mul_inv (χ x)]
  simp only [Units.val_mul,Units.val_inv_eq_inv_val]
  field_simp

private theorem correlation_sum (nd : Function.Injective (bilinear q)) (v : G) :
    ∑ t, ∑ x, ((b v x : k) * (q.val x : k) / (q.val (t*x) : k)) =
      (Fintype.card G : k) / (q.val v : k) := by
  rw [Finset.sum_eq_single v]
  · simp [correlation]
  · intro t _ ne
    rw [correlation,sum_character _ (div_ne (nd.ne (Ne.symm ne))),zero_div]
  · simp

/-- The ratio of a quadratic form to its pullback by a bilinear
isometry is represented by an isotropic element of order dividing two. -/
theorem defect [CharZero k] (nd : Function.Injective (bilinear q)) (f : G ≃* G)
    (h : ∀ x y, b (f x) (f y) = b x y) :
    ∃ v, v * v = 1 ∧ q.val v = 1 ∧ ∀ x, q.val (f x) = b v x * q.val x := by
  let χ : G →* kˣ := MonoidHom.mk' (fun x => q.val (f x) / q.val x) (by
    intro x y
    rw [map_mul,q_mul,q_mul,h]
    simp only [mul_div_mul_left_eq_div,mul_div_mul_comm])
  have eq : (∑ t, ∑ x, (χ x : k) * (q.val x : k) / (q.val (t*x) : k)) =
      (Fintype.card G : k) := by
    have a := correlation_sum q nd 1
    rw [q_one,Units.val_one,div_one] at a
    rw [← a,Finset.sum_comm,Finset.sum_comm (f := fun t x =>
      (b 1 x : k) * (q.val x : k) / (q.val (t*x) : k))]
    have aux (x : G) (z : k) :
        ∑ t, z / (q.val (t*x) : k) = ∑ t, z / (q.val t : k) :=
      Equiv.sum_comp (Equiv.mulRight x) (fun t => z / (q.val t : k))
    simp only [aux,map_one,MonoidHom.one_apply,Units.val_one,one_mul]
    have val (x : G) : (χ x : k) * (q.val x : k) = (q.val (f x) : k) :=
      congrArg Units.val (div_mul_cancel _ _)
    simp only [val]
    exact Equiv.sum_comp f.toEquiv (fun x => ∑ t, (q.val x : k) / (q.val t : k))
  have nz : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨v,hv⟩ : ∃ v, χ = b v := by
    by_contra! no
    apply nz
    rw [← eq]
    exact Finset.sum_eq_zero fun t _ => by
      rw [correlation,sum_character _ (div_ne (no t)),zero_div]
  rw [hv,correlation_sum q nd v] at eq
  have one : q.val v = 1 := Units.ext
    (mul_left_cancel₀ nz (by rw [Units.val_one,mul_one,← (div_eq_iff (q.val v).ne_zero).mp eq]))
  have val (x : G) : q.val (f x) = b v x * q.val x :=
    (div_eq_iff_eq_mul).mp (congrArg (fun p : G →* kˣ => p x) hv)
  refine ⟨v,nd (MonoidHom.ext fun x => ?_),one,val⟩
  have a := h x x
  rw [bilinear_self,bilinear_self,val,mul_mul_mul_comm] at a
  rw [map_mul,map_one,MonoidHom.mul_apply,MonoidHom.one_apply]
  exact mul_right_cancel (a.trans (one_mul _).symm)

end CatLib.PointedPicard
