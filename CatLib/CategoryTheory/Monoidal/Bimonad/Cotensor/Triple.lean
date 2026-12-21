/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 22:26:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Balance

/-! # The underlying associator for tensor-stable cotensors -/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C] {H : C}
open Limits Induced LaxCentralCoalgebra
variable [ComonObj H]

namespace Cotensor
variable (S : Cotensor H)
variable (M N P : Comodule H)
local notation "L" => S.obj (S.obj M N) P
local notation "R" => S.obj M (S.obj N P)

def li : (L).A ⟶ M.A ⊗ N.A ⊗ P.A :=
  S.i (S.obj M N) P ≫ S.expandLeft M N P

def ri : (R).A ⟶ (M.A ⊗ N.A) ⊗ P.A :=
  S.i M (S.obj N P) ≫ S.expandRight M N P

theorem li_balanced :
    S.li M N P ≫ M.A ◁ S.r.first N P = S.li M N P ≫ M.A ◁ second N P :=
  (S.left_iff M N P _).mp (S.p _ _).condition

theorem ri_balanced :
    S.ri M N P ≫ S.r.first M N ▷ P.A = S.ri M N P ≫ second M N ▷ P.A :=
  (S.right_iff M N P _).mp (S.p _ _).condition

def forwards : (L).A ⟶ M.A ⊗ (S.obj N P).A :=
  letI := S.left M.A N P
  (isLimitForkMapOfIsLimit (tensorLeft M.A) (S.p N P).condition (S.p N P).limit).lift
    (Fork.ofι _ (S.li_balanced M N P))

def backwards : (R).A ⟶ (S.obj M N).A ⊗ P.A :=
  letI := S.right P.A M N
  (isLimitForkMapOfIsLimit (tensorRight P.A) (S.p M N).condition (S.p M N).limit).lift
    (Fork.ofι _ (S.ri_balanced M N P))

@[reassoc] theorem forwards_fac : S.forwards M N P ≫ M.A ◁ S.i N P = S.li M N P :=
  letI := S.left M.A N P
  (isLimitForkMapOfIsLimit (tensorLeft M.A) (S.p N P).condition (S.p N P).limit).fac
    (Fork.ofι _ (S.li_balanced M N P)) WalkingParallelPair.zero

@[reassoc] theorem backwards_fac : S.backwards M N P ≫ S.i M N ▷ P.A = S.ri M N P :=
  letI := S.right P.A M N
  (isLimitForkMapOfIsLimit (tensorRight P.A) (S.p M N).condition (S.p M N).limit).fac
    (Fork.ofι _ (S.ri_balanced M N P)) WalkingParallelPair.zero

@[reassoc] theorem condition (M N : Comodule H) :
    S.i M N ≫ S.r.first M N = S.i M N ≫ second M N := (S.p M N).condition

def forward : (L).A ⟶ (R).A :=
  (S.p M (S.obj N P)).lift (S.forwards M N P) (by
    rw [S.right_iff,expandRight,S.forwards_fac_assoc,li,expandLeft]
    simp only [assoc,Iso.hom_inv_id_assoc,← comp_whiskerRight,S.condition])

def backward : (R).A ⟶ (L).A :=
  (S.p (S.obj M N) P).lift (S.backwards M N P) (by
    rw [S.left_iff,expandLeft,S.backwards_fac_assoc,ri,expandRight]
    simp only [assoc,Iso.inv_hom_id_assoc,← whiskerLeft_comp,S.condition])

@[reassoc] theorem forward_i :
    S.forward M N P ≫ S.i M (S.obj N P) = S.forwards M N P := (S.p _ _).fac _ _

@[reassoc] theorem backward_i :
    S.backward M N P ≫ S.i (S.obj M N) P = S.backwards M N P := (S.p _ _).fac _ _

def triple : (L).A ≅ (R).A where
  hom := S.forward M N P
  inv := S.backward M N P
  hom_inv_id := by
    rw [← cancel_mono (S.i (S.obj M N) P),← cancel_mono (S.i M N ▷ P.A),assoc,assoc,
      S.backward_i_assoc,S.backwards_fac,ri,expandRight,S.forward_i_assoc,S.forwards_fac_assoc,
      li,expandLeft,assoc,assoc,Iso.hom_inv_id,comp_id,id_comp]
  inv_hom_id := by
    rw [← cancel_mono (S.i M (S.obj N P)),← cancel_mono (M.A ◁ S.i N P),assoc,assoc,
      S.forward_i_assoc,S.forwards_fac,li,expandLeft,S.backward_i_assoc,S.backwards_fac_assoc,
      ri,expandRight,assoc,assoc,Iso.inv_hom_id,comp_id,id_comp]

end Cotensor
end CatLib.Bimonad
