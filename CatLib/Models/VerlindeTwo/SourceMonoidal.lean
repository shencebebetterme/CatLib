/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:39:22 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorNaturality
public import Mathlib.CategoryTheory.Monoidal.Linear

/-! # The monoidal category of presented quantum summands

Pentagon and triangle are the equalities of basis permutations of
quadruples and triples. The tensor product in this category uses the
full tensor product basis before any negligible morphisms are removed.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open CategoryTheory Matrix Weight
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Permutation
variable (k : Type) [Field k] {I J L M : Type}
    [DecidableEq I] [DecidableEq J] [DecidableEq L]

private def perm (e : J ≃ I) : Matrix J I k := (1 : Matrix I I k).submatrix e id

omit [DecidableEq L] in
private theorem perm_mul [Fintype J] (e : J ≃ I) (d : L ≃ J) :
    perm k d * perm k e = perm k (d.trans e) := by
  unfold perm
  ext i j
  simp only [Matrix.mul_apply,submatrix_apply,id_eq,Matrix.one_apply,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Equiv.trans_apply]

omit [DecidableEq J] in
private theorem perm_tensor (e : J ≃ I) (d : M ≃ L) :
    perm k e ⊗ₖ perm k d = perm k (Equiv.prodCongr e d) := by
  ext i j
  simp [perm,Matrix.one_apply,Matrix.kroneckerMap_apply,Prod.ext_iff,ite_and]
  split_ifs <;> rfl

private theorem perm_inverse (e : J ≃ I) :
    (1 : Matrix I I k).submatrix id e = perm k e.symm := by
  ext i j
  simp [perm,Matrix.one_apply,Equiv.symm_apply_eq]

end Permutation

variable {k : Type} [Field k] {q : k} {hq : IsPrimitiveRoot q 8}

/-- Coherence of the coordinate associator. -/
theorem tensor_pentagon (W X Y Z : Summand hq) :
    tensorMap (tensorAssoc W X Y).hom (𝟙 Z) ≫ (tensorAssoc W (tensorObj X Y) Z).hom ≫
      tensorMap (𝟙 W) (tensorAssoc X Y Z).hom =
    (tensorAssoc (tensorObj W X) Y Z).hom ≫ (tensorAssoc W X (tensorObj Y Z)).hom := by
  apply Subtype.ext
  change
    ((perm k (Equiv.refl W.I) ⊗ₖ perm k (Equiv.prodAssoc X.I Y.I Z.I).symm) *
      perm k (Equiv.prodAssoc W.I (X.I × Y.I) Z.I).symm) *
      (perm k (Equiv.prodAssoc W.I X.I Y.I).symm ⊗ₖ perm k (Equiv.refl Z.I)) =
    perm k (Equiv.prodAssoc W.I X.I (Y.I × Z.I)).symm *
      perm k (Equiv.prodAssoc (W.I × X.I) Y.I Z.I).symm
  simp only [perm_tensor,perm_mul]
  rfl

/-- Coherence of the coordinate unitors. -/
theorem tensor_triangle (X Y : Summand hq) :
    (tensorAssoc X (alcove hq vacuum) Y).hom ≫ tensorMap (𝟙 X) (tensorLeftUnit Y).hom =
      tensorMap (tensorRightUnit X).hom (𝟙 Y) := by
  apply Subtype.ext
  let e := Equiv.uniqueProd Y.I (BasisIndex vacuum)
  let d := Equiv.prodUnique X.I (BasisIndex vacuum)
  change
    (perm k (Equiv.refl X.I) ⊗ₖ (1 : Matrix Y.I Y.I k).submatrix id e) *
      perm k (Equiv.prodAssoc X.I (BasisIndex vacuum) Y.I).symm =
    (1 : Matrix X.I X.I k).submatrix id d ⊗ₖ perm k (Equiv.refl Y.I)
  rw [perm_inverse,perm_inverse,perm_tensor,perm_tensor,perm_mul]
  rfl

instance sourceMonoidal : MonoidalCategory (Summand hq) where
  tensorObj := tensorObj
  tensorHom := tensorMap
  whiskerLeft X _ _ g := tensorMap (𝟙 X) g
  whiskerRight f Y := tensorMap f (𝟙 Y)
  tensorUnit := alcove hq vacuum
  associator := tensorAssoc
  leftUnitor := tensorLeftUnit
  rightUnitor := tensorRightUnit
  tensorHom_def f g := by
    rw [← tensorMap_comp,Category.comp_id,Category.id_comp]
  id_tensorHom_id := tensorMap_id
  tensorHom_comp_tensorHom f g f' g' := (tensorMap_comp f f' g g').symm
  whiskerLeft_id := tensorMap_id
  id_whiskerRight := tensorMap_id
  associator_naturality := tensorAssoc_naturality
  leftUnitor_naturality := tensorLeftUnit_naturality
  rightUnitor_naturality := tensorRightUnit_naturality
  pentagon := tensor_pentagon
  triangle := tensor_triangle

instance sourcePreadditive : MonoidalPreadditive (Summand hq) where
  whiskerLeft_zero {_ _ _} := Subtype.ext (Matrix.kronecker_zero _)
  zero_whiskerRight {_ _ _} := Subtype.ext (Matrix.zero_kronecker _)
  whiskerLeft_add f g := tensorMap_add_right _ f g
  add_whiskerRight f g := tensorMap_add_left f g _

instance sourceLinear : MonoidalLinear k (Summand hq) where
  whiskerLeft_smul X _ _ r f := tensorMap_smul_right r (𝟙 X) f
  smul_whiskerRight r _ _ f X := tensorMap_smul_left r f (𝟙 X)

end CatLib.VerlindeTwo.Summand
