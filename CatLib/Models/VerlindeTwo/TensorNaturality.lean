/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:35:36 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorConstraints

/-! # Naturality of the coordinate tensor constraints -/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Matrix Weight
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k : Type} [Field k]

section Reindex
variable {I I' J J' : Type} [Fintype I] [Fintype I'] [Fintype J] [Fintype J']
    [DecidableEq I] [DecidableEq I'] (e : J ≃ I) (e' : J' ≃ I') (f : Matrix I' I k)
    (g : Matrix J' J k) (h : f.submatrix e' e = g)
include h

omit [Fintype J'] in
private theorem perm_naturality :
    (1 : Matrix I' I' k).submatrix e' id * f = g * (1 : Matrix I I k).submatrix e id := by
  rw [← h,submatrix_mul_equiv,Matrix.mul_one]
  conv_rhs => rw [← Matrix.one_mul f,submatrix_mul _ _ e' id id Function.bijective_id,
    submatrix_id_id]

omit [Fintype J] in
private theorem perm_inv_naturality :
    (1 : Matrix I' I' k).submatrix id e' * g = f * (1 : Matrix I I k).submatrix id e := by
  rw [← h,submatrix_mul_equiv,Matrix.one_mul]
  conv_lhs => rw [← Matrix.mul_one f,submatrix_mul _ _ id id e Function.bijective_id,
    submatrix_id_id]

end Reindex

variable {q : k} {hq : IsPrimitiveRoot q 8}
    {X Y Z X' Y' Z' : Summand hq}

/-- Rebracketing commutes with the full tensor product of three maps. -/
@[reassoc]
theorem tensorAssoc_naturality (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorMap (tensorMap f g) h ≫ (tensorAssoc X' Y' Z').hom =
      (tensorAssoc X Y Z).hom ≫ tensorMap f (tensorMap g h) := by
  apply Subtype.ext
  exact perm_naturality (Equiv.prodAssoc X.I Y.I Z.I).symm (Equiv.prodAssoc X'.I Y'.I Z'.I).symm
    ((f.val ⊗ₖ g.val) ⊗ₖ h.val) (f.val ⊗ₖ (g.val ⊗ₖ h.val))
    (Matrix.kronecker_assoc' f.val g.val h.val)

local notation "U" => BasisIndex vacuum

@[reassoc]
theorem tensorLeftUnit_naturality (f : X ⟶ X') :
    tensorMap (𝟙 (alcove hq vacuum)) f ≫ (tensorLeftUnit X').hom =
      (tensorLeftUnit X).hom ≫ f := by
  apply Subtype.ext
  refine perm_inv_naturality (Equiv.uniqueProd X.I U) (Equiv.uniqueProd X'.I U)
    f.val ((1 : Matrix U U k) ⊗ₖ f.val) ?_
  ext i j
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,Subsingleton.elim i.1 j.1]

@[reassoc]
theorem tensorRightUnit_naturality (f : X ⟶ X') :
    tensorMap f (𝟙 (alcove hq vacuum)) ≫ (tensorRightUnit X').hom =
      (tensorRightUnit X).hom ≫ f := by
  apply Subtype.ext
  refine perm_inv_naturality (Equiv.prodUnique X.I U) (Equiv.prodUnique X'.I U)
    f.val (f.val ⊗ₖ (1 : Matrix U U k)) ?_
  ext i j
  simp [Matrix.kroneckerMap_apply,Matrix.one_apply,Subsingleton.elim i.2 j.2]

end CatLib.VerlindeTwo.Summand
