/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:06:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.PrimaryExclusion

/-! # Intertwining and normalization over a local ring
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable {H : Type} [Group H] {L : MRep H D R} {B X Y : MRep G D R}
    {U : Matrix D D R}

structure Intertwines (X Y : MRep G D R) (U : Matrix D D R) : Prop where
  unit : IsUnit U
  commutes : ∀ g, U * Y g = X g * U

theorem Intertwines.map (i : Intertwines X Y U) (f : R →+* S) :
    Intertwines (scalar f X) (scalar f Y) (f.mapMatrix U) := by
  refine ⟨i.unit.map _,fun g => ?_⟩
  exact (map_mul f.mapMatrix U (Y g)).symm.trans
    ((congrArg f.mapMatrix (i.commutes g)).trans (map_mul _ _ _))

theorem Intertwines.reduce (i : Intertwines X Y U) (f : R →+* S)
    (t : f.mapMatrix U = 1) : scalar f X = scalar f Y := by
  apply MonoidHom.ext
  intro g
  have e := (i.map f).commutes g
  rw [t,one_mul,mul_one] at e
  exact e.symm

theorem exists_intertwiner (X : MRep G D R) (u : IsUnit U) :
    ∃ Y, Intertwines X Y U := by
  let w := u.unit
  let Y : MRep G D R :=
    { toFun := fun g => (↑w⁻¹ : Matrix D D R) * X g * w.val
      map_one' := by rw [map_one,mul_one,Units.inv_mul]
      map_mul' := fun g k => by
        rw [map_mul]
        simp only [mul_assoc,Units.mul_inv_cancel_left] }
  refine ⟨Y,u,fun g => ?_⟩
  change w.val * ((↑w⁻¹ : Matrix D D R) * X g * w.val) = X g * w.val
  rw [mul_assoc,Units.mul_inv_cancel_left]

theorem Intertwines.linear_map {X Y : MRep G D ℂ} {U : Matrix D D ℂ}
    (i : Intertwines X Y U) :
    ∃ u : End ℂ (D → ℂ), IsUnit u ∧ ∀ g, u * linear Y g = linear X g * u :=
  ⟨LinearMap.toMatrixAlgEquiv'.symm U,i.unit.map _,fun g =>
    (map_mul LinearMap.toMatrixAlgEquiv'.symm U (Y g)).symm.trans
      ((congrArg LinearMap.toMatrixAlgEquiv'.symm (i.commutes g)).trans (map_mul _ _ _))⟩

theorem Intertwines.summand {X Y : MRep G D ℂ} {U : Matrix D D ℂ}
    (i : Intertwines X Y U) : Summand (linear X) (linear Y) := by
  obtain ⟨_,u,k⟩ := i.linear_map
  exact Summand.of_unit u k

def columns (b : D → G) (o : D) (X : MRep G D R) : Matrix D D R :=
  Matrix.of fun i j => X (b j) i o

theorem map_columns (f : R →+* S) :
    f.mapMatrix (columns b o X) = columns b o (scalar f X) := rfl

theorem Based.columns_one (a : Based b o B) : columns b o B = 1 :=
  Matrix.ext fun i j => a.action j i

theorem columns_col (e : b o = 1) (X : MRep G D R) (M : Matrix D D R) :
    (M * columns b o X).col o = M.col o := by
  funext i
  change (∑ j, M i j * X (b o) j o) = _
  rw [e,map_one]
  exact Matrix.ext_iff.mpr (mul_one M) i o


theorem Intertwines.columns (e : b o = 1) (h : Intertwines X Y (columns b o X)) (g : G) :
    (Deformation.columns b o X).mulVec ((Y g).col o) = (X g).col o := by
  change (Deformation.columns b o X * Y g).col o = _
  rw [h.commutes,columns_col e]

theorem Intertwines.action (e : b o = 1)
    (h : Intertwines X Y (Deformation.columns b o X)) (i j : D) :
    Y (b i) j o = (1 : Matrix D D R) j i := by
  have t : (Y (b i)).col o = (1 : Matrix D D R).col i := by
    apply Matrix.mulVec_injective_of_isUnit h.unit
    rw [h.columns e]
    change _ = (Deformation.columns b o X * 1).col i
    rw [mul_one]
    rfl
  exact congrFun t j
end CatLib.Frobenius.Deformation
