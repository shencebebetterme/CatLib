/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:12:04 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks
public import CatLib.FusionCategory.FusionMultiplicity.SingleVertex

/-! # Simultaneous conjugation on the repeated channel -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {I M G k : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  [AddCommGroup G] {N : Rules I M} (S : NearGroup N G) (R : N.Recoupling k)
set_option quotPrecheck false
local notation "ℓ" => S.line
local notation "X" => S.star
local notation "u" => N.unitSlot

open Matrix
open scoped Kronecker

def repeated : N.GaugeVertex := ⟨(X,X,X),S.star_ne_unit,S.star_ne_unit⟩

def basisChange (U : (Matrix M M k)ˣ) : N.VertexGauge k :=
  N.singleVertexGauge S.repeated S.xxx U

variable (U : (Matrix M M k)ˣ)
local notation "A" => S.basisChange U • R

omit [Fintype I] in
theorem basis_action (a b c : I) :
    (N.vertexAction k a b c (S.basisChange U)).val =
      if (a,b,c) = (X,X,X) then U.val else 1 := N.singleVertex_action _ _ _ a b c

theorem basis_fixed (a b c d x y : I)
    (l : (a,b,x) ≠ (X,X,X)) (m : (x,c,d) ≠ (X,X,X))
    (r : (b,c,y) ≠ (X,X,X)) (t : (a,y,d) ≠ (X,X,X)) :
    (A).forward a b c d x y = R.forward a b c d x y :=
  R.singleVertex_fixed S.repeated S.xxx U a b c d x y l m r t

theorem basis_left (g : G) :
    S.left (A) g * U.val = U.val * S.left R g := by
  have e := R.vertex_intertwines (S.basisChange U) (ℓ g) X X X X X
  simp [S.basis_action,S.ne] at e
  exact Rules.Slots.intertwine false true u u U.val e

theorem basis_middle (g : G) :
    S.middle (A) g * U.val = U.val * S.middle R g := by
  have e := R.vertex_intertwines (S.basisChange U) X (ℓ g) X X X X
  simp [S.basis_action,S.ne] at e
  exact Rules.Slots.intertwine false false u u U.val e

theorem basis_right (g : G) :
    S.right (A) g * U.val = U.val * S.right R g := by
  have e := R.vertex_intertwines (S.basisChange U) X X (ℓ g) X X X
  simp [S.basis_action,S.ne] at e
  exact Rules.Slots.intertwine true false u u U.val e

theorem basis_rotation (g : G) :
    S.rotation (A) g * U.val = U.val * S.rotation R g := by
  have e := R.vertex_intertwines (S.basisChange U) X X X (ℓ g) X X
  simp [S.basis_action,S.ne] at e
  exact Rules.Slots.intertwine true true u u U.val e

theorem basis_cross (a b : G) : S.cross (A) a b = S.cross R a b := by
  exact congrFun (congrFun (S.basis_fixed R U X X X X (ℓ a) (ℓ b)
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)

theorem basis_gXg (a b : G) : S.gXg (A) a b = S.gXg R a b := by
  exact congrFun (congrFun (S.basis_fixed R U (ℓ a) X (ℓ b) X X X
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)

theorem basis_normal (h : S.Normal R) : S.Normal (A) where
  ggg a b c := (congrFun (congrFun (S.basis_fixed R U (ℓ a) (ℓ b) (ℓ c) (ℓ (a+b+c)) (ℓ (a+b)) (ℓ (b+c))
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)).trans
    (h.ggg a b c)
  ggX a b := (congrFun (congrFun (S.basis_fixed R U (ℓ a) (ℓ b) X X (ℓ (a+b)) X
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)).trans
    (h.ggX a b)
  Xgg a b := (congrFun (congrFun (S.basis_fixed R U X (ℓ a) (ℓ b) X X (ℓ (a+b))
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)).trans
    (h.Xgg a b)
  gXX a b := (congrFun (congrFun (S.basis_fixed R U (ℓ a) X X (ℓ b) X (ℓ (b-a))
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)).trans
    (h.gXX a b)
  XXg a b := (congrFun (congrFun (S.basis_fixed R U X X (ℓ a) (ℓ b) (ℓ (b-a)) X
    (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne]) (by simp [S.ne])) (u,u)) (u,u)).trans
    (h.XXg a b)

theorem basis_cup (a : G) :
    U.valᵀ * (S.cup (A) a * U.val) = S.cup R a := by
  have e := R.vertex_intertwines (S.basisChange U) X X X X (ℓ a) X
  simp [S.basis_action,S.ne] at e
  ext i j
  have w := congrFun (congrFun e (u,u)) (i,j)
  simp [Matrix.mul_apply,Fintype.sum_prod_type] at w
  exact Eq.trans (by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_left_comm]
    rfl) w

theorem basis_cap (a : G) :
    S.cap (A) a = U.val * (S.cap R a * U.valᵀ) := by
  have e := R.vertex_intertwines (S.basisChange U) X X X X X (ℓ a)
  simp [S.basis_action,S.ne] at e
  ext i j
  have w := congrFun (congrFun e (i,j)) (u,u)
  simp [Matrix.mul_apply,Fintype.sum_prod_type] at w
  exact Eq.trans w (by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [mul_assoc,mul_comm (U.val j q)]
    rfl)

theorem basis_core :
    (A).forward X X X X X X * (U.val ⊗ₖ U.val) =
      (U.val ⊗ₖ U.val) * R.forward X X X X X X := by
  simpa [S.basis_action] using R.vertex_intertwines (S.basisChange U) X X X X X X

end CatLib.FusionMultiplicity.NearGroup
