/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:13:14 +08:00
-/
module

public import CatLib.GroupTheory.CrossedModule

/-! # Transporting crossed modules along isomorphisms -/

@[expose] public section
namespace CatLib.CrossedModule
variable {M P N Q : Type*} [Group M] [Group P] [Group N] [Group Q]
  (D : CrossedModule M P) (f : N ≃* M) (g : Q ≃* P)

def transportAction : Q →* MulAut N where
  toFun q := (f.trans (D.action (g q))).trans f.symm
  map_one' := by
    apply MulEquiv.ext
    intro n
    change f.symm (D.action (g 1) (f n)) = n
    rw [map_one,map_one]
    exact f.symm_apply_apply _
  map_mul' a b := by
    apply MulEquiv.ext
    intro n
    change f.symm (D.action (g (a*b)) (f n)) =
      f.symm (D.action (g a) (f (f.symm (D.action (g b) (f n)))))
    rw [f.apply_symm_apply,map_mul,map_mul]
    rfl

def transport : CrossedModule N Q where
  boundary := g.symm.toMonoidHom.comp (D.boundary.comp f.toMonoidHom)
  action := D.transportAction f g
  equivariant q n := by
    change g.symm (D.boundary (f (f.symm (D.action (g q) (f n))))) =
      q * g.symm (D.boundary (f n)) * q⁻¹
    rw [f.apply_symm_apply,D.equivariant,map_mul,map_mul,map_inv,g.symm_apply_apply]
  peiffer m n := by
    change f.symm (D.action (g (g.symm (D.boundary (f m)))) (f n)) = _
    rw [g.apply_symm_apply,D.peiffer,map_mul,map_mul,map_inv,f.symm_apply_apply,f.symm_apply_apply]

end CatLib.CrossedModule
