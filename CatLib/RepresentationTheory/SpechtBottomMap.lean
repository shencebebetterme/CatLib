/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:58 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungBottom
public import CatLib.RepresentationTheory.SpechtColors

/-! # The regular bimodule on words avoiding the first row

Record the values on bijections with the lower cells as coefficients
in the smaller group algebra. Permuting positions acts on the left.
Permuting colors in the lower diagram acts on the right by the inverse.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra
variable {n : ℕ} (p : Nat.Partition n) (k : Type) [Field k]
local notation "I" => Fin (depth p)
local notation "G" => Perm (I)
local notation "V" => Colors k n (depth p)

def bottomMap : (V) →ₗ[k] k[G] where
  toFun v := MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm
    (fun g : G => v (bottom p ∘ (g⁻¹ : G))))
  map_add' v w := by ext g; rfl
  map_smul' c v := by ext g; rfl

@[simp] theorem bottomMap_coeff (v : V) (g : G) :
    (bottomMap p k v).coeff g = v (bottom p ∘ (g⁻¹ : G)) := rfl

theorem bottomMap_places (b : k[G]) (v : V) :
    bottomMap p k (places k n (depth p) b v) = b * bottomMap p k v := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,LinearMap.add_apply,map_add,ha,hb,add_mul]
  | single g c =>
    rw [MonoidAlgebra.single_eq_algebraMap_mul_of,← Algebra.smul_def,map_smul,
      LinearMap.smul_apply,map_smul,smul_mul_assoc]
    congr 1
    ext t
    rw [bottomMap_coeff,places_apply]
    change _ = (MonoidAlgebra.single g (1 : k) * bottomMap p k v).coeff t
    rw [MonoidAlgebra.coeff_single_mul_apply,one_mul,bottomMap_coeff,mul_inv_rev,inv_inv]
    rfl

theorem bottomMap_color (a : Perm (Fin n)) (b : G)
    (h : ∀ i, a (bottom p i) = bottom p (b i)) (v : V) :
    bottomMap p k (colors k n (depth p) (MonoidAlgebra.of k _ a) v) =
      bottomMap p k v * MonoidAlgebra.of k _ b⁻¹ := by
  ext t
  rw [bottomMap_coeff,colors_apply]
  change _ = (bottomMap p k v * MonoidAlgebra.single b⁻¹ 1).coeff t
  rw [MonoidAlgebra.coeff_mul_single_apply,mul_one,bottomMap_coeff,inv_inv,mul_inv_rev]
  congr 1
  funext i
  apply a.injective
  change a (a.symm _) = a (bottom p ((b⁻¹ : G) _))
  rw [a.apply_symm_apply,h]
  exact congrArg (bottom p) (b.apply_symm_apply _).symm

theorem bottomMap_up (b : G) (v : V) :
    bottomMap p k (colors k n (depth p) (MonoidAlgebra.of k _ (up p b)) v) =
      bottomMap p k v * MonoidAlgebra.of k _ b⁻¹ :=
  bottomMap_color p k _ b (up_bottom p b) v

end CatLib.Specht
