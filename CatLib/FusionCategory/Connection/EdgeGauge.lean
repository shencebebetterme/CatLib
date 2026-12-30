/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:43:24 +08:00
-/
module

public import CatLib.FusionCategory.Connection.EdgeAdjunction

/-! # Symmetric normalization of a self-adjoint edge basis -/

@[expose] public section
noncomputable section
namespace CatLib.Connection
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Category
variable {k I : Type*} [Field k] [Fintype I] {C : Type*} [Category* C]
    [Preadditive C] [Linear k C] {V : I → C} {X G : C ⥤ C} {R S : I → I → Prop}
    (b : Basis k V) (h : Vertical V X R) (g : Vertical V G S)

namespace Vertical

variable (a : X ⊣ X) (d : I → k)

def Normalized : Prop := ∀ x y, R x y → h.bend b a x y = d y

variable [X.Linear k]

variable {b h a d} in
theorem Normalized.rescale (u : h.Normalized b a d) (w : I → I → k) (nz : ∀ x y, w x y ≠ 0)
    (sym : ∀ x y, R x y → w x y * w y x = 1) :
    (h.rescale w nz).Normalized b a d := by
  intro x y e
  rw [bend_rescale,sym x y e,div_one,u x y e]

/-- Choose one gauge on unordered pairs of edges. The only use of
algebraic closure is the choice of a square root at a loop. -/
theorem normalize [IsAlgClosed k] [LinearOrder I]
    (sym : ∀ {x y}, R x y → R y x) (nz : ∀ x, d x ≠ 0)
    (r : ∀ x y, R x y → h.bend b a x y / h.bend b a y x = d y / d x) :
    ∃ H : Vertical V X R, H.Normalized b a d := by
  let t (x y : I) := if R x y then h.bend b a x y / d y else 1
  have nt (x y : I) : t x y ≠ 0 := by
    dsimp only [t]
    split
    · exact div_ne_zero (h.bend_ne b a x y ‹_›) (nz y)
    exact one_ne_zero
  have st (x y : I) (e : R x y) : t x y = t y x := by
    dsimp only [t]
    rw [ite_eq_left e,ite_eq_left (sym e),div_eq_div_iff (nz y) (nz x)]
    simpa only [mul_comm] using
      (div_eq_div_iff (h.bend_ne b a y x (sym e)) (nz x)).mp (r x y e)
  choose u hu using fun x => IsAlgClosed.exists_pow_nat_eq (t x x) (by decide : 0 < (2 : ℕ))
  let w (x y : I) := if x < y then t x y else if x = y then u x else 1
  have nw (x y : I) : w x y ≠ 0 := by
    have nu : u x ≠ 0 := fun e => nt x x (by rw [← hu,e]; norm_num)
    dsimp only [w]
    split
    · exact nt x y
    split
    · exact nu
    exact one_ne_zero
  refine ⟨h.rescale w nw,?_⟩
  intro x y e
  have eq : w x y * w y x = t x y := by
    rcases lt_trichotomy x y with v|v|v
    · simp [w,v,not_lt_of_ge v.le,ne_of_gt v]
    · subst y
      simp [w,← pow_two,hu]
    · simp [w,v,not_lt_of_ge v.le,ne_of_gt v,st x y e]
  rw [h.bend_rescale,eq,show t x y = _ from ite_eq_left e,div_div_eq_mul_div,
    mul_comm,mul_div_cancel_right₀ _ (h.bend_ne b a x y e)]

end Vertical

end CatLib.Connection
