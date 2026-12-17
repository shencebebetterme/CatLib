/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:13:58 +08:00
-/
module

public import CatLib.GroupTheory.PicardAction

/-! # Detecting the simultaneous change of degree and dual coordinate -/

@[expose] public section
namespace CatLib.PointedPicard
open AbelianThreeCocycle
variable {G A : Type*} [CommGroup G] [CommGroup A] {q : quadraticForms G A}

/-- An isometry on the double acting on degrees by g and preserving the
positive copy must act by the contragredient on characters. -/
theorem eq_lift (F : orthogonal (double q)) (g : orthogonal q.val)
    (deg : ∀ z, (F.val z).1 = g.val z.1)
    (pos : ∀ x, F.val (x,1) = (g.val x,1)) : F.val = lift G A g.val := by
  have t (χ : G →* A) : (F.val (1,χ)).2 = χ.comp g.val.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := g.val.surjective x
    have h : polar (double q) (F.val (1,χ)) (F.val (x,1)) =
        polar (double q) (1,χ) (x,1) := by
      rw [polar,polar,← map_mul,F.property,F.property,F.property]
    rw [pos,pairing,pairing,deg] at h
    simpa only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply,
      map_one,MonoidHom.one_apply,mul_one] using h
  apply MulEquiv.ext
  rintro ⟨x,χ⟩
  refine Prod.ext (deg (x,χ)) ?_
  change (F.val (x,χ)).2 = χ.comp g.val.symm.toMonoidHom
  conv_lhs => rw [show (x,χ) = (x,(1 : G →* A)) * (1,χ) by simp,map_mul,pos,Prod.snd_mul,one_mul]
  exact t χ

end CatLib.PointedPicard
