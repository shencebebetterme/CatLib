/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:37:03 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.DualCancellation
public import CatLib.TensorCategory.Distinguished.RadfordUnitComparison

/-! # Tensor periods of the double right dual -/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Category FusionCenter
set_option maxHeartbeats 600000
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual
variable {C : Type*} [Category* C] [MonoidalCategory C]
set_option backward.isDefEq.respectTransparency false

variable {F G H : C ⥤ C} {a : Tensorator F} {b : Tensorator G} {c : Tensorator H}

/-- A comparison of tensor functors before specifying their unit maps. -/
structure TensorComparison {F G : C ⥤ C} (a : Tensorator F) (b : Tensorator G) where
  iso : F ≅ G
  tensor (X Y : C) : (a X Y).hom ≫ iso.hom.app (X ⊗ Y) =
    (iso.hom.app X ⊗ₘ iso.hom.app Y) ≫ (b X Y).hom

namespace TensorComparison

def trans (u : TensorComparison a b) (v : TensorComparison b c) : TensorComparison a c where
  iso := u.iso ≪≫ v.iso
  tensor X Y := by
    simp only [Iso.trans_hom,NatTrans.comp_app]
    rw [← assoc,u.tensor,assoc,v.tensor,← assoc,tensorHom_comp_tensorHom]

def symm (u : TensorComparison a b) : TensorComparison b a where
  iso := u.iso.symm
  tensor X Y := by
    apply (cancel_mono (u.iso.hom.app (X ⊗ Y))).mp
    simp only [Iso.symm_hom,assoc,Iso.inv_hom_id_app,comp_id,u.tensor]
    rw [← assoc,tensorHom_comp_tensorHom,Iso.inv_hom_id_app,Iso.inv_hom_id_app,id_tensorHom_id,id_comp]

def refl (a : Tensorator F) : TensorComparison a a where
  iso := Iso.refl _
  tensor X Y := by simp

/-- Extend a comparison by postcomposition. -/
def post (u : TensorComparison a b) (hc : Coherent c) :
    TensorComparison (composite a c) (composite b c) where
  iso := Functor.isoWhiskerRight u.iso H
  tensor X Y := by
    change ((c _ _).hom ≫ H.map (a X Y).hom) ≫ H.map (u.iso.hom.app (X ⊗ Y)) =
      (H.map (u.iso.hom.app X) ⊗ₘ H.map (u.iso.hom.app Y)) ≫ (c _ _).hom ≫ H.map (b X Y).hom
    rw [assoc,← H.map_comp,u.tensor,H.map_comp,← assoc (_ ⊗ₘ _),hc.natural,assoc]

/-- Start at F and append n copies of H. -/
def afterFun (F H : C ⥤ C) : ℕ → C ⥤ C
  | 0 => F
  | n+1 => afterFun F H n ⋙ H

def afterTensor (a : Tensorator F) (c : Tensorator H) : ∀ n, Tensorator (afterFun F H n)
  | 0 => a
  | n+1 => composite (afterTensor a c n) c

def postMany (u : TensorComparison a b) (hc : Coherent c) :
    ∀ n, TensorComparison (afterTensor a c n) (afterTensor b c n)
  | 0 => u
  | n+1 => (postMany u hc n).post hc

def start (hc : Coherent c) :
    ∀ n, TensorComparison (powerTensor c n) (afterTensor (powerTensor c 0) c n)
  | 0 => refl _
  | n+1 => (start hc n).post hc

def add (hc : Coherent c) (m : ℕ) :
    ∀ n, TensorComparison (afterTensor (powerTensor c m) c n) (powerTensor c (m+n))
  | 0 => refl _
  | n+1 => (add hc m n).post hc

def extend (a : Tensorator F) (b : Tensorator G) (hc : Coherent c) :
    ∀ n, TensorComparison (afterTensor (composite (composite a b) c) c n)
      (afterTensor (composite a b) c (n+1))
  | 0 => refl _
  | n+1 => by
    exact (extend a b hc n).post hc

end TensorComparison

open TensorComparison
variable [RigidCategory C]

/-- Insert a dual cancellation after a given tensor functor. -/
def insertDual (a : Tensorator F) :
    TensorComparison a (composite (composite a (leftTensorator C)) (rightTensorator C)) where
  iso := (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F (cancelDouble C)
  tensor X Y := by
    let L := doubleLeftDual C
    let R := doubleDual C
    let i := cancelDouble C
    change (a X Y).hom ≫ 𝟙 _ ≫ i.hom.app (F.obj (X ⊗ Y)) =
      ((𝟙 _ ≫ i.hom.app (F.obj X)) ⊗ₘ (𝟙 _ ≫ i.hom.app (F.obj Y))) ≫
        (doubleDualTensor (L.obj (F.obj X)) (L.obj (F.obj Y))).hom ≫
          R.map ((doubleLeftDualTensor (F.obj X) (F.obj Y)).hom ≫ L.map (a X Y).hom)
    simp only [id_comp,R.map_comp]
    have e := i.hom.naturality (a X Y).hom
    erw [e,cancelDouble_tensor,assoc]
    simp only [composite,Iso.trans_hom,Functor.mapIso_hom,assoc]
    rfl

def cancelPower : ∀ n, TensorComparison (powerTensor (rightTensorator C) 0)
    (afterTensor (powerTensor (leftTensorator C) n) (rightTensorator C) n)
  | 0 => refl _
  | n+1 => (cancelPower n).trans
      (((insertDual (powerTensor (leftTensorator C) n)).postMany rightCoherent n).trans
        (extend _ _ rightCoherent n))

/-- A comparison of the nth powers of the two double duals gives a
tensor-compatible return of the right double dual after 2n steps. -/
def doublePeriod {n : ℕ} (u : TensorComparison (powerTensor (leftTensorator C) n)
    (powerTensor (rightTensorator C) n)) :
    TensorComparison (powerTensor (rightTensorator C) 0)
      (powerTensor (rightTensorator C) (n+n)) :=
  (cancelPower n).trans ((u.postMany rightCoherent n).trans (add rightCoherent n n))


section Finite

variable (k : Type*) [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FiniteTensorCategory k B]

include k in
/-- Radford's formula gives a period twice any tensor order of the
distinguished object. -/
theorem period_of_distinguished {D : B} (hD : IsDistinguishedObject D) {n : ℕ}
    (e : tensorPowerObject D n ≅ 𝟙_ B) :
    Nonempty (TensorComparison (powerTensor (rightTensorator B) 0)
      (powerTensor (rightTensorator B) (n+n))) := by
  let fixed : (doubleDual B).obj D ≅ D :=
    (((hD.isTensorInvertible k).dual (Dᘁ : B)).dualIso D ((Dᘁ : B)ᘁ : B)).symm
  obtain ⟨i,hi⟩ := (twisted k hD).power_iso rightCoherent doubleDualUnit.symm fixed e
  exact ⟨doublePeriod (n := n) ⟨i,hi⟩⟩

include k in
theorem exists_period (B : Type*) [Category* B] [FiniteTensorCategory k B] :
    ∃ r : ℕ, 0 < r ∧ Nonempty (TensorComparison (powerTensor (rightTensorator B) 0)
      (powerTensor (rightTensorator B) r)) := by
  obtain ⟨n,hn,i,hi⟩ := exists_power_iso k B
  exact ⟨n+n,by omega,⟨doublePeriod (n := n) ⟨i,hi⟩⟩⟩

end Finite


/-- If powers n and n+m are both tensor-isomorphic to the identity,
so is the mth power. -/
def periodDiff {n m : ℕ}
    (u : TensorComparison (powerTensor (rightTensorator C) 0)
      (powerTensor (rightTensorator C) n))
    (v : TensorComparison (powerTensor (rightTensorator C) 0)
      (powerTensor (rightTensorator C) (n+m))) :
    TensorComparison (powerTensor (rightTensorator C) 0)
      (powerTensor (rightTensorator C) m) :=
  v.trans (((start rightCoherent m).trans
    ((u.postMany rightCoherent m).trans (add rightCoherent n m))).symm)

section Least

open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B]
  [FiniteTensorCategory k B]

/-- Shimizu's m(C), computed with the tensorators of Radford's formula. -/
def doubleDualOrder : ℕ := Nat.find (exists_period k B)

theorem doubleDualOrder_pos : 0 < doubleDualOrder k B :=
  (Nat.find_spec (exists_period k B)).1

theorem doubleDualOrder_spec :
    Nonempty (TensorComparison (powerTensor (rightTensorator B) 0)
      (powerTensor (rightTensorator B) (doubleDualOrder k B))) :=
  (Nat.find_spec (exists_period k B)).2

theorem doubleDualOrder_dvd {n : ℕ} (u : TensorComparison (powerTensor (rightTensorator B) 0)
    (powerTensor (rightTensorator B) n)) : doubleDualOrder k B ∣ n := by
  let r := doubleDualOrder k B
  have hr : 0 < r := doubleDualOrder_pos k B
  change r ∣ n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · rw [h]; exact dvd_zero _
    have le : r ≤ n := Nat.find_min' (exists_period k B) ⟨by omega,⟨u⟩⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨w⟩ := doubleDualOrder_spec k B
    exact dvd_add (dvd_refl r) (ih m (by omega) (periodDiff w u))

/-- Equation (6.14), also for a nonminimal tensor order. -/
theorem doubleDualOrder_dvd_twice {D : B} (hD : IsDistinguishedObject D) {n : ℕ}
    (e : tensorPowerObject D n ≅ 𝟙_ B) : doubleDualOrder k B ∣ 2*n := by
  rw [two_mul]
  obtain ⟨u⟩ := period_of_distinguished k hD e
  exact doubleDualOrder_dvd k B u

end Least

end CatLib.Radford
