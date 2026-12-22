/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:56:53 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Regular

/-! # Coinduction is also left adjoint to restriction for finite index -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open CategoryTheory ModuleEilenbergWatts
open scoped ModuleCat
variable {N M : Type} [Ring N] [Ring M] [StarRing N] [StarRing M]
  [Algebra ℂ N] [Algebra ℂ M]
variable (P : Inclusion N M)

namespace Inclusion
variable (X : ModuleCat.{0} N)

def insert (v : X) : P.coind.obj X :=
  ((P.pair 1) ≫ element v).hom

theorem insert_apply (v : X) (x : M) : P.entries (P.insert X v) x = P.E x • v := by
  change P.E (x * 1) • v = _
  rw [mul_one]

def unitApp : X ⟶ P.action.obj X :=
  ModuleCat.ofHom (X:=X) (Y:=P.action.obj X) {
    toFun := P.insert X
    map_add' := fun v w => by
      apply P.coind_ext; intro x
      change P.entries (P.insert X (v+w)) x = P.entries (P.insert X v) x + P.entries (P.insert X w) x
      rw [insert_apply,insert_apply,insert_apply,smul_add]
    map_smul' := fun a v => by
      apply P.coind_ext; intro x
      change P.entries (P.insert X (a • v)) x = P.entries (P.insert X v) (x * P.ι a)
      rw [insert_apply,insert_apply,P.right,mul_smul] }

def unit : 𝟭 _ ⟶ P.action where
  app := P.unitApp
  naturality {X Y} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    apply P.coind_ext
    intro x
    change P.entries (P.insert Y (f.hom v)) x = f.hom (P.entries (P.insert X v) x)
    rw [insert_apply,insert_apply,map_smul]

end Inclusion

namespace Basis
variable {P} (B : Basis P) (Y : ModuleCat.{0} M)

def contract (f : P.coind.obj (P.res.obj Y)) : Y := ∑ i, star (B.b i) • (P.entries f (B.b i) : Y)

theorem contract_mul (m : M) (f : P.coind.obj (P.res.obj Y)) :
    B.contract Y (m • f) = m • B.contract Y f := by
  have aux (x : M) : (P.entries f x : Y) =
      ∑ i, P.ι (P.E (x * star (B.b i))) • (P.entries f (B.b i) : Y) := by
    have h := congrArg (fun z : M => (P.entries f z : Y)) (B.expand x)
    change P.entries f (∑ i, P.ι (P.E (x * star (B.b i))) * B.b i : M) = _ at h
    rw [map_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun _ _ => P.entries_left f _ _)
  unfold contract
  calc
    _ = ∑ i, star (B.b i) • ∑ j, P.ι (P.E (B.b i * m * star (B.b j))) •
        (P.entries f (B.b j) : Y) :=
      Finset.sum_congr rfl fun i _ => congrArg (star (B.b i) • ·) (aux (B.b i * m))
    _ = ∑ j, (∑ i, star (B.b i) * P.ι (P.E (B.b i * (m * star (B.b j))))) •
        (P.entries f (B.b j) : Y) := by
      simp only [Finset.smul_sum,Finset.sum_smul,mul_smul,mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp_rw [B.expand_star,Finset.smul_sum,mul_smul]

def counitApp : P.coind.obj (P.res.obj Y) ⟶ Y :=
  ModuleCat.ofHom (X:=P.coind.obj (P.res.obj Y)) (Y:=Y) {
    toFun := B.contract Y
    map_add' := fun f g => by
      simp only [contract,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => smul_add (star (B.b i))
        (P.entries f (B.b i) : Y) (P.entries g (B.b i) : Y)
    map_smul' := B.contract_mul Y }

def counit : P.res ⋙ P.coind ⟶ 𝟭 _ where
  app := B.counitApp
  naturality {Y Z} f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    change B.contract Z _ = f.hom (B.contract Y g)
    rw [contract,contract,map_sum]
    exact Finset.sum_congr rfl fun i _ => (f.hom.map_smul (star (B.b i))
      (P.entries g (B.b i) : Y)).symm

theorem insert_contract (y : Y) :
    B.contract Y (P.insert (P.res.obj Y) y) = y := by
  have e := B.expand_star 1
  simp only [mul_one] at e
  unfold contract
  simp_rw [P.insert_apply]
  change ∑ i, star (B.b i) • P.ι (P.E (B.b i)) • y = y
  simp_rw [← mul_smul,← Finset.sum_smul,e,one_smul]

theorem coind_contract (X : ModuleCat.{0} N) (f : P.coind.obj X) :
    B.contract (P.coind.obj X) ((P.coind.map (P.unitApp X)).hom f) = f := by
  apply P.coind_ext
  intro x
  unfold contract
  let read : P.coind.obj X →+ X := {
    toFun := fun g => P.entries g x
    map_zero' := rfl
    map_add' _ _ := rfl }
  change read (∑ i, star (B.b i) • P.insert X (P.entries f (B.b i))) = _
  rw [map_sum]
  change (∑ i, P.entries (P.insert X (P.entries f (B.b i))) (x * star (B.b i))) = _
  simp_rw [P.insert_apply]
  have e := congrArg (fun z : M => P.entries f z) (B.expand x)
  rw [map_sum] at e
  exact (Finset.sum_congr rfl fun _ _ => (P.entries_left f _ _).symm).trans e

def adjunction : P.coind ⊣ P.res where
  unit := P.unit
  counit := B.counit
  left_triangle_components X := ModuleCat.hom_ext (LinearMap.ext (B.coind_contract X))
  right_triangle_components Y := ModuleCat.hom_ext (LinearMap.ext (B.insert_contract Y))

end Basis

end CatLib.Subfactor
