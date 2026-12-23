/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:13:31 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.PointTest
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

/-! # Regular changes of three-cocycle representative on an affine group scheme -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle
open TensorProduct QuasiBialgebra QuasiBialgebra.Character WithConv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096
universe u
variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
local notation "Δ" => Coalgebra.comul (R:=k) (A:=H)
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "T₄" => H ⊗[k] (H ⊗[k] (H ⊗[k] H))

local notation "δ" => Bialgebra.comulAlgHom k H
variable {R : Type u} [CommRing R]
local notation "D" => WithConv (H →ₐ[k] R)

/-- Regular two-cochain on scheme-valued points. -/
def cochain [Algebra k R] (J : (T₂)ˣ) (a b : D) : Rˣ :=
  Units.map (eval₂ a b).toMonoidHom J

open TensorLeg in
/-- The inhomogeneous group coboundary as a regular function on triples. -/
def boundary (J : (T₂)ˣ) : (T₃)ˣ :=
  (Units.map lastTwo.toMonoidHom J * Units.map (deltaLast (δ)).toMonoidHom J) /
    (Units.map (TensorLeg.deltaFirst (δ)).toMonoidHom J * Units.map firstTwo.toMonoidHom J)

section
variable [Bialgebra k R]

private theorem first_face (a b c : D) (x : T₂) :
    eval₃ a b c (TensorLeg.deltaFirst (δ) x) = eval₂ (a*b) c x := by
  induction x with
  | add _ _ p q => rw [map_add,map_add,map_add,p,q]
  | tmul x y =>
    change eval₃ a b c (TensorProduct.assoc k H H H ((Δ) x ⊗ₜ[k] y)) = _
    rw [two,← eval_comul]
    generalize (Δ) x = t
    induction t with
    | add _ _ p q => rw [add_tmul,map_add,map_add,map_add,p,q,add_mul]
    | tmul x z => simp [mul_assoc]

private theorem last_face (a b c : D) (x : T₂) :
    eval₃ a b c (TensorLeg.deltaLast (δ) x) = eval₂ a (b*c) x := by
  induction x with
  | add _ _ p q => rw [map_add,map_add,map_add,p,q]
  | tmul x y =>
    change eval₃ a b c (x ⊗ₜ[k] (Δ) y) = _
    rw [three,two,eval_comul]

private theorem outer_face (a b c : D) (x : T₂) :
    eval₃ a b c (TensorLeg.firstTwo x) = eval₂ a b x := by
  induction x with
  | add _ _ p q => rw [map_add,map_add,map_add,p,q]
  | tmul x y =>
    change eval₃ a b c (x ⊗ₜ[k] (y ⊗ₜ[k] (1:H))) = _
    simp

theorem boundary_apply (J : (T₂)ˣ) (a b c : D) :
    pointValues (boundary J) a b c = associatorCoboundary (cochain J) a b c := by
  have last : eval₃ a b c (TensorLeg.lastTwo J.val) = eval₂ b c J.val := by
    change eval₃ a b c ((1:H) ⊗ₜ[k] J.val) = _
    simp
  unfold pointValues boundary associatorCoboundary
  rw [map_div,map_mul,map_mul]
  congr 2 <;> apply Units.ext
  · exact last
  · exact last_face a b c _
  · exact first_face a b c _
  · exact outer_face a b c _

end

/-- A constant at the two unit slices is allowed. -/
def Balanced (J : (T₂)ˣ) : Prop :=
  ∀ (R : Type u) [CommRing R] [Bialgebra k R] (a b : WithConv (H →ₐ[k] R)),
    cochain J a 1 = cochain J 1 b

variable (ω : CoordinateCocycle k H) (J : (H ⊗[k] H)ˣ) (bal : Balanced J)

private theorem moved [Bialgebra k R] (a b c : D) :
    pointValues (ω.val / boundary J) a b c =
      pointValues ω.val a b c / associatorCoboundary (cochain J) a b c := by
  rw [← boundary_apply]
  exact map_div (Units.map (eval₃ a b c).toMonoidHom) _ _

/-- Divide by a regular coboundary, retaining the normalization. -/
def adjust : CoordinateCocycle k H :=
  ofPoints (ω.val / boundary J) (by
    intro R _ _ a b c d
    simp only [moved,div_mul_div_comm,
      associatorCoboundary_isCocycle (cochain J) a b c d]
    rw [show pointValues ω.val (a*b) c d * pointValues ω.val a b (c*d) = _ from
      point_pentagon R ω.quasi rfl a b c d]
    rfl) (by
    intro a b
    rw [moved,show pointValues ω.val a 1 b = 1 from point_unit ω.quasi rfl a b]
    simp [associatorCoboundary,bal (T₂) a b,mul_comm])

theorem adjust_val : (ω.adjust J bal).val = ω.val / boundary J := rfl

end CatLib.CoordinateCocycle
