/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:45:21 +08:00
-/
module

public import CatLib.GroupTheory.BinarySymplectic
public import CatLib.GroupTheory.IsocategoricalGroup

/-! # The affine symplectic group and its invariant character pairing -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {V : Type} [CommGroup V]
open SemidirectProduct Isocategorical
namespace BinarySymplectic
variable (p : BinarySymplectic V)
local notation "Sp" => p.symplectic

abbrev affine := SemidirectProduct V (Sp) (Sp).subtype

local notation "G" => p.affine
instance [Finite V] : Finite (G) := Finite.of_equiv (V × (Sp)) equivProd.symm

abbrev translations : Subgroup (G) := (rightHom : (G) →* (Sp)).ker

local notation "A" => p.translations
def line : V ≃* (A) where
  toFun x := ⟨inl x,rfl⟩
  invFun x := x.val.left
  left_inv _ := rfl
  right_inv x := Subtype.ext (SemidirectProduct.ext rfl (show 1 = x.val.right from
    (show x.val.right = 1 from x.property).symm))
  map_mul' _ _ := Subtype.ext (map_mul inl _ _)

instance : IsMulCommutative (A) := by
  refine ⟨⟨fun a b => ?_⟩⟩
  exact p.line.symm.injective (by rw [map_mul,map_mul,mul_comm])

theorem conj_line (g : G) (x : V) :
    MulAut.conjNormal g (p.line x) = p.line (g.right.val x) := by
  apply Subtype.ext
  change g * inl x * g⁻¹ = inl (g.right.val x)
  rw [mul_inv_eq_iff_eq_mul]
  apply SemidirectProduct.ext
  · change g.left * g.right.val x = g.right.val x * g.left
    rw [mul_comm]
  · simp

def character : V ≃* ((A) →* ℂˣ) where
  toFun x := (p.form x).comp p.line.symm.toMonoidHom
  invFun χ := p.form.symm (χ.comp p.line.toMonoidHom)
  left_inv x := by
    apply p.form.injective
    rw [MulEquiv.apply_symm_apply]
    ext
    simp
  right_inv χ := by
    dsimp only
    rw [MulEquiv.apply_symm_apply]
    ext
    simp
  map_mul' x y := by rw [map_mul]; rfl

theorem eval (x y : V) : p.character x (p.line y) = p.form x y :=
  congrArg (p.form x) (p.line.symm_apply_apply _)

/-- The data of Etingof–Gelaki §4 on the translation subgroup. -/
abbrev datum : Datum (G) where
  «A» := A
  R := p.character.symm.trans p.line
  diag χ := by
    obtain ⟨x,rfl⟩ := p.character.surjective χ
    rw [MulEquiv.trans_apply,MulEquiv.symm_apply_apply,p.eval,p.diag]
  invariant g a b := by
    obtain ⟨x,rfl⟩ := p.line.surjective a
    obtain ⟨y,rfl⟩ := p.line.surjective b
    rw [p.conj_line,p.conj_line]
    change p.character (p.line.symm (p.line _)) (p.line _) =
      p.character (p.line.symm (p.line _)) (p.line _)
    rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,p.eval,p.eval]
    exact g.right.property x y

theorem act_character (g : G) (x : V) :
    p.datum.act (p.datum.q g) (p.character x) = p.character (g.right.val x) := by
  apply p.datum.R.injective
  rw [Datum.act_R]
  change MulAut.conjNormal g (p.line (p.character.symm (p.character x))) =
    p.line (p.character.symm (p.character _))
  rw [MulEquiv.symm_apply_apply,MulEquiv.symm_apply_apply,p.conj_line]

end BinarySymplectic
end CatLib
