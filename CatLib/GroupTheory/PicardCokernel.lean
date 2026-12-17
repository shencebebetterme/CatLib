/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:55:03 +08:00
-/
module

public import CatLib.GroupTheory.PicardSplitImage
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The action of the pointed Picard cokernel on the radical -/

@[expose] public section
noncomputable section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
variable {G k : Type*} [CommGroup G] [Field k] {q : quadraticForms G kˣ}

theorem preserve_radical (g : orthogonal q.val) (x : (bilinear q).ker) :
    g.val x ∈ (bilinear q).ker := by
  apply MonoidHom.mem_ker.mpr
  apply MonoidHom.ext
  intro y
  obtain ⟨z,rfl⟩ := g.val.surjective y
  have h : bilinear q x z = 1 := DFunLike.congr_fun (MonoidHom.mem_ker.mp x.property) z
  change polar q.val (g.val x) (g.val z) = 1
  rw [polar,← map_mul,g.property,g.property,g.property]
  exact h

def onRadical (q : quadraticForms G kˣ) : orthogonal q.val →* MulAut (bilinear q).ker where
  toFun g :=
    { toFun x := ⟨g.val x,preserve_radical g x⟩
      invFun x := ⟨g.val.symm x,preserve_radical (g⁻¹ : orthogonal q.val) x⟩
      left_inv _ := Subtype.ext (g.val.symm_apply_apply _)
      right_inv _ := Subtype.ext (g.val.apply_symm_apply _)
      map_mul' x y := Subtype.ext (map_mul g.val x.val y.val) }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem onRadical_eq_one (g : orthogonal q.val) :
    onRadical q g = 1 ↔ ∀ x ∈ (bilinear q).ker, g.val x = x := by
  constructor
  · intro e x hx
    exact congrArg Subtype.val (DFunLike.congr_fun e ⟨x,hx⟩)
  · intro h
    exact MulEquiv.ext fun x => Subtype.ext (h x.val x.property)

instance boundary_normal (q : quadraticForms G kˣ) : (boundary q).range.Normal :=
  (crossedModule q).range_normal

abbrev Cokernel (q : quadraticForms G kˣ) := orthogonal q.val ⧸ (boundary q).range

/-- The homomorphism from the cokernel in (62) in pointed coordinates. -/
def cokernelAction (q : quadraticForms G kˣ) : Cokernel q →* MulAut (bilinear q).ker :=
  QuotientGroup.lift _ (onRadical q) (by
    rintro _ ⟨m,rfl⟩
    exact (onRadical_eq_one _).mpr (fixes_radical m))

theorem cokernelAction_injective {V : Type*} [CommGroup V] [Finite G] [Finite V]
    [IsAlgClosed k] [CharZero k] {v : quadraticForms V kˣ} {p : G →* V} {s : V →* G}
    (pull : ∀ x, q.val x = v.val (p x)) (sec : Function.RightInverse s p)
    (nd : Function.Injective (bilinear v)) (odd : Odd (Nat.card V)) :
    Function.Injective (cokernelAction q) := by
  apply (injective_iff_map_eq_one _).mpr
  intro z
  induction z using QuotientGroup.induction_on with
  | _ g =>
    intro e
    rw [QuotientGroup.eq_one_iff]
    rw [split_image pull sec nd odd,← pull_radical pull sec nd]
    exact (onRadical_eq_one g).mp e

end CatLib.PointedPicard
