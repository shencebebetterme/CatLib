/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:51:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.RelationAlgebra
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! # Commutators and coordinates of central elements
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v

namespace Relations
variable {k : Type u} [CommRing k] {n : ℕ} (c : Fin n → k)

def u : Test c := (coordinates c).symm (0,1,0,0)
def v (i : Fin n) : Test c := (coordinates c).symm (0,0,Pi.single i 1,0)
def z : Test c := (coordinates c).symm (0,0,0,1)

def coeff (i : Fin n) : Test c →ₗ[k] k where
  toFun x := (coordinates c x).2.2.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coeff_v (i j : Fin n) :
    coeff c i (v c j) = if i = j then 1 else 0 := by
  simp [coeff, v, Pi.single_apply]

theorem commutator (x y : Test c) :
    x*y - y*x =
      ((coordinates c x).2.1 * weight c (coordinates c y).2.2.1 -
       (coordinates c y).2.1 * weight c (coordinates c x).2.2.1) • z c := by
  apply (coordinates c).injective
  rw [map_sub, map_smul, z, LinearEquiv.apply_symm_apply]
  have h (a b : Test c) : coordinates c (a*b) =
      (a.fst * b.fst, parts c (a.fst • b.snd + b.fst • a.snd + a.snd * b.snd)) := rfl
  rw [h, h]
  change _ = ((parts c x.snd).1 * weight c (parts c y.snd).2.1 -
    (parts c y.snd).1 * weight c (parts c x.snd).2.1) • _
  simp [parts_mul, mul_comm x.fst y.fst, add_comm (x.fst • _) (y.fst • _)]

theorem commutator_v (x : Test c) (i : Fin n) :
    x * v c i - v c i * x = c i • ((coordinates c x).2.1 • z c) := by
  rw [commutator, smul_smul]
  simp [v, weight_apply, Pi.single_apply, mul_comm]

theorem center_relation (x : Subalgebra.center k (Test c)) :
    ∑ i, c i * coeff c i x.val = 0 := by
  have h := sub_eq_zero.mpr (Subalgebra.mem_center_iff.mp x.property (u c))
  rw [commutator] at h
  have e := congrArg (fun a => (coordinates c a).2.2.2) h
  simpa [u, z, weight_apply, coeff] using e

end Relations

end CatLib.ModuleObjects
