/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:01:10 +08:00
-/
module

public import CatLib.GroupTheory.SignDiagonal

/-! # Bicharacters with a prescribed characteristic element -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
universe u
variable {G A : Type u} [CommGroup G] [CommGroup A]

/-- The diagonal is evaluation on the distinguished element. -/
def characteristicPairs (u : G) (A : Type u) [CommGroup A] : Subgroup (G →* G →* A) where
  carrier := {b | ∀ x, b x x = b x u}
  one_mem' _ := rfl
  mul_mem' {f g} h t x := by simp [h x,t x]
  inv_mem' {f} h x := by simp [h x]

namespace CharacteristicPairing
variable {u : G}

def value (u : G) (A : Type u) [CommGroup A] : characteristicPairs u A →* A :=
  MonoidHom.mk' (fun b => b.val u u) fun _ _ => rfl

def row (u : G) (b : G →* G →* A) (h : b u u = 1) : (G ⧸ Subgroup.zpowers u) →* A :=
  QuotientGroup.lift _ (MonoidHom.mk' (fun x => b x u) (fun x y => by simp))
    (Subgroup.zpowers_le.mpr h)

theorem row_sign (hu : u * u = 1) (b : G →* G →* A) (h : b u u = 1)
    (x : G ⧸ Subgroup.zpowers u) : row u b h x * row u b h x = 1 := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    change b x u * b x u = 1
    rw [← map_mul,hu,map_one]

variable [Finite G]

def adjust (u : G) (b : G →* G →* A) (h : b u u = 1) : G →* G →* A :=
  b * (sign_lift_at (A := A) u).choose (row u b h)

theorem adjust_mul (b c : G →* G →* A) (h : b u u = 1) (t : c u u = 1) (e : (b*c) u u = 1) :
    adjust u (b*c) e = adjust u b h * adjust u c t := by
  have r : row u (b*c) e = row u b h * row u c t := by
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ => rfl
  rw [adjust,adjust,adjust,r,map_mul,mul_mul_mul_comm]

theorem adjust_row (hu : u * u = 1) (b : G →* G →* A) (h : b u u = 1) (x : G) :
    adjust u b h x u = b x u := by
  have s := (sign_lift_at (A := A) u).choose_spec _ (row_sign hu b h) x
  simp only [adjust,MonoidHom.mul_apply,s.2,mul_one]

theorem adjust_diag (hu : u * u = 1) (b : G →* G →* A) (h : b u u = 1) (x : G) :
    adjust u b h x x = b x x * b x u := by
  have s := (sign_lift_at (A := A) u).choose_spec _ (row_sign hu b h) x
  simp only [adjust,MonoidHom.mul_apply,s.1]
  rfl

theorem adjust_twice (hu : u * u = 1) (b : G →* G →* A) (h : b u u = 1)
    (t : adjust u b h u u = 1) : adjust u (adjust u b h) t = b := by
  have r : row u (adjust u b h) t = row u b h := by
    apply MonoidHom.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ x => exact adjust_row hu b h x
  have e : row u b h * row u b h = 1 := MonoidHom.ext (row_sign hu b h)
  rw [adjust,r,adjust,mul_assoc,← map_mul,e,map_one,mul_one]

/-- Alternating pairings account for exactly the kernel of evaluation. -/
def kernelEquiv (A : Type u) [CommGroup A] (hu : u * u = 1) :
    alternatingPairs G A ≃* (value u A).ker := by
  let f (b : alternatingPairs G A) : (value u A).ker :=
    ⟨⟨adjust u b.val (b.property u),fun x => by
      rw [adjust_diag hu,adjust_row hu,b.property x,one_mul]⟩,by
      exact (adjust_row hu b.val _ u).trans (b.property u)⟩
  let g (b : (value u A).ker) : alternatingPairs G A :=
    ⟨adjust u b.val.val b.property,fun x => by
      exact (adjust_diag hu b.val.val b.property x).trans (by rw [b.val.property x,← map_mul,hu,map_one])⟩
  exact { toFun := f
          invFun := g
          left_inv b := Subtype.ext (adjust_twice hu b.val _ _)
          right_inv b := Subtype.ext (Subtype.ext (adjust_twice hu b.val.val _ _))
          map_mul' b c := Subtype.ext (Subtype.ext (adjust_mul b.val c.val _ _ _)) }

end CharacteristicPairing
end CatLib
