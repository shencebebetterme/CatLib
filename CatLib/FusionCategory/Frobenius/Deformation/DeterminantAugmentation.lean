/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:36:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.ArithmeticCuts

/-! # Determinant normalization over a commutative coefficient ring
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Matrix Polynomial Filter Topology
variable {G I J R : Type} [Group G] [Fintype I] [DecidableEq I] [CommRing R]
    [Fintype J] [DecidableEq J]

def normalizedBlocks (F : MRep G I R) : MRep G (I ⊕ Fin 1) R where
  toFun g := fromBlocks (F g) 0 0 (Matrix.diagonal fun _ => (F g⁻¹).det)
  map_one' := by simp [fromBlocks_one]
  map_mul' g h := by
    simp only [map_mul,_root_.mul_inv_rev,det_mul,fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
      add_zero,zero_add,diagonal_mul_diagonal]
    rw [mul_comm (F h⁻¹).det]

def normalizedRep (F : MRep G I R) (e : I ⊕ Fin 1 ≃ J) : MRep G J R :=
  (Matrix.reindexAlgEquiv R R e).toMonoidHom.comp (normalizedBlocks F)

variable (F : MRep G I R) (e : I ⊕ Fin 1 ≃ J)

theorem normalized_det (g : G) : (normalizedRep F e g).det = 1 := by
  change (Matrix.reindex e e (fromBlocks (F g) 0 0
    (Matrix.diagonal fun _ : Fin 1 => (F g⁻¹).det))).det = 1
  rw [det_reindex_self,det_fromBlocks_zero₂₁,det_fin_one,diagonal_apply_eq,← det_mul,
    ← map_mul,mul_inv_cancel,map_one,det_one]

theorem normalized_charpoly (g : G) :
    (normalizedRep F e g⁻¹).charpoly = (X - C (F g).det) * (F g⁻¹).charpoly := by
  change (Matrix.reindex e e (fromBlocks (F g⁻¹) 0 0
    (Matrix.diagonal fun _ : Fin 1 => (F g⁻¹⁻¹).det))).charpoly = _
  rw [inv_inv,charpoly_reindex,charpoly_fromBlocks_zero₂₁,charpoly_diagonal,mul_comm]
  simp

theorem normalized_congr {g h : G} (eq : F g = F h) :
    normalizedRep F e g = normalizedRep F e h := by
  have u : F.toHomUnits g = F.toHomUnits h := Units.ext eq
  have t : F g⁻¹ = F h⁻¹ := congrArg Units.val
    (show F.toHomUnits g⁻¹ = F.toHomUnits h⁻¹ by rw [map_inv,map_inv,u])
  exact congrArg (Matrix.reindexAlgEquiv R R e) (show normalizedBlocks F g = normalizedBlocks F h
    by simp [normalizedBlocks,t,eq])

theorem normalized_charpoly_map {A : Type} [CommRing A] (p : A →+* R)
    (T : (Matrix I I A)ˣ) {g : G} (q : p.mapMatrix T.val = F g) :
    (normalizedRep F e g⁻¹).charpoly =
      ((X - C T.val.det) * (T⁻¹).val.charpoly).map p := by
  have u : Units.map p.mapMatrix.toMonoidHom T = F.toHomUnits g := Units.ext q
  have h : p.mapMatrix (T⁻¹).val = F g⁻¹ :=
    congrArg Units.val (show Units.map p.mapMatrix.toMonoidHom T⁻¹ = F.toHomUnits g⁻¹ by
      rw [map_inv,u,map_inv])
  rw [normalized_charpoly,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
    Polynomial.map_C,p.map_det,q,← Matrix.charpoly_map,← RingHom.mapMatrix_apply,h]

end CatLib.Frobenius.Deformation
