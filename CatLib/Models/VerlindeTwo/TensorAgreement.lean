/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:34:29 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorBifunctor
public import CatLib.Models.VerlindeTwo.QuotientPaths

/-! # Comparing tensor constraints with the chosen fusion bases

The coordinate changes for the two products and the two triple modules
are identity matrices. The unitors are the chosen vacuum projections.
Thus neither whiskering nor changing presentations adds a gauge scalar.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo.Summand
open QuantumSL2.Generators.Summand (tensorMap tensorLeftUnit tensorRightUnit tensorAssoc)
open CategoryTheory Matrix Weight
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)
    (a b c u v : Weight)

local notation "V" => alcove hq

theorem tensorAssoc_alcove :
    (tensorAssoc (V a) (V b) (V c)).hom ≫ tensorMap (𝟙 (V a)) (tensorPairIso hq b c).hom ≫
      (tensorRightIso hq a b c).hom =
    tensorMap (tensorPairIso hq a b).hom (𝟙 (V c)) ≫ (tensorLeftIso hq a b c).hom ≫
      (tripleIso hq a b c).hom := by
  apply Subtype.ext
  let L := (BasisIndex a × BasisIndex b) × BasisIndex c
  let R := BasisIndex a × (BasisIndex b × BasisIndex c)
  let m := (1 : Matrix L L k).submatrix (Equiv.prodAssoc _ _ _).symm id
  change (1 : Matrix R R k) *
      ((1 : Matrix (BasisIndex a) (BasisIndex a) k) ⊗ₖ
        (1 : Matrix (BasisIndex b × BasisIndex c) (BasisIndex b × BasisIndex c) k)) * m =
    (m * (1 : Matrix L L k)) * ((1 : Matrix (BasisIndex a × BasisIndex b)
      (BasisIndex a × BasisIndex b) k) ⊗ₖ (1 : Matrix (BasisIndex c) (BasisIndex c) k))
  rw [one_kronecker_one,one_kronecker_one,Matrix.one_mul,Matrix.one_mul,
    Matrix.mul_one,Matrix.mul_one]

private theorem transport {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (m : Matrix I J k) : m = (1 : Matrix I I k) * m * (1 : Matrix J J k) := by
  rw [Matrix.one_mul,Matrix.mul_one]

variable [CharZero k]

theorem rawAppendInc_eq :
    rawAppendInc hq a b c u =
      (tensorPairIso hq u c).inv ≫ tensorMap (rawInc hq a b u) (𝟙 (V c)) ≫
        (tensorLeftIso hq a b c).hom := by
  apply Subtype.ext
  let m := inc q a b u ⊗ₖ (1 : Matrix (BasisIndex c) (BasisIndex c) k)
  exact transport m

theorem rawPrependProj_eq :
    rawPrependProj hq a b c v =
      (tensorRightIso hq a b c).inv ≫ tensorMap (𝟙 (V a)) (rawProj hq b c v) ≫
        (tensorPairIso hq a v).hom := by
  apply Subtype.ext
  let m := (1 : Matrix (BasisIndex a) (BasisIndex a) k) ⊗ₖ proj q b c v
  exact transport m

theorem tensorLeftUnit_alcove :
    (tensorLeftUnit (V a)).hom = (tensorPairIso hq vacuum a).hom ≫ rawProj hq vacuum a a := by
  apply Subtype.ext
  change (1 : Matrix (BasisIndex a) (BasisIndex a) k).submatrix id
    (Equiv.uniqueProd (BasisIndex a) (BasisIndex vacuum)) = proj q vacuum a a *
      (1 : Matrix (BasisIndex vacuum × BasisIndex a) (BasisIndex vacuum × BasisIndex a) k)
  rw [Matrix.mul_one]
  ext i j
  simp [Matrix.one_apply,proj,projEntry,Fin.ext_iff,eq_comm]

theorem tensorRightUnit_alcove :
    (tensorRightUnit (V a)).hom = (tensorPairIso hq a vacuum).hom ≫ rawProj hq a vacuum a := by
  apply Subtype.ext
  change (1 : Matrix (BasisIndex a) (BasisIndex a) k).submatrix id
    (Equiv.prodUnique (BasisIndex a) (BasisIndex vacuum)) = proj q a vacuum a *
      (1 : Matrix (BasisIndex a × BasisIndex vacuum) (BasisIndex a × BasisIndex vacuum) k)
  rw [Matrix.mul_one]
  cases a <;> ext i j
  · rw [Subsingleton.elim i 0,Subsingleton.elim j (0,0)]
    simp [Matrix.one_apply,proj,projEntry]
  all_goals simp [Matrix.one_apply,proj,projEntry,Fin.ext_iff,eq_comm]

local notation "P" => project hq

theorem appendInc_eq :
    appendInc hq a b c u =
      (P).map (tensorPairIso hq u c).inv ≫
        ((quotientTensor hq).map (channelInc hq a b u)).app ((P).obj (V c)) ≫
        (P).map (tensorLeftIso hq a b c).hom := by
  rw [appendInc,rawAppendInc_eq,(P).map_comp,(P).map_comp,channelInc,quotientTensor_map_app]

theorem prependProj_eq :
    prependProj hq a b c v =
      (P).map (tensorRightIso hq a b c).inv ≫
        ((quotientTensor hq).obj ((P).obj (V a))).map (channelProj hq b c v) ≫
        (P).map (tensorPairIso hq a v).hom := by
  rw [prependProj,rawPrependProj_eq,(P).map_comp,(P).map_comp,channelProj,
    quotientTensor_obj_map]

end CatLib.VerlindeTwo.Summand
