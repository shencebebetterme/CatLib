/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:06:37 +08:00
-/
module

public import CatLib.FusionCategory.Center.RationalSurjection
public import CatLib.FusionCategory.Center.FPDimension

/-! # Detecting noncentral classes using duality in the center -/

@[expose] public section
noncomputable section
namespace CatLib.GrothendieckRing
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
    [FusionCategory k C]
local notation "K" => GrothendieckRing C

section
variable (sd : ∀ i : SimpleClass (Center C), (dualHom k (of i.rep.1)).unop = of i.rep.1)

include sd in
theorem forget_self_dual (z : GrothendieckRing (Center C)) :
    (dualHom k (centralForget z : K)).unop = (centralForget z : K) := by
  let _ := FusionCategory.center k C
  let _ := SimpleClass.fintype k (Center C)
  let T := (MulOpposite.opAddEquiv.symm.toAddMonoidHom.comp (dualHom k (C:=C)).toAddMonoidHom).toIntLinearMap
  let U := (mapTensor (Center.forget C)).toAddMonoidHom.toIntLinearMap
  have e : T.comp U = U := by
    apply (compositionBasis k (C:=Center C)).ext
    intro i
    rw [compositionBasis_apply]
    change (dualHom k (mapTensor (Center.forget C) (of i.rep))).unop =
      mapTensor (Center.forget C) (of i.rep)
    rw [mapTensor_of]
    exact sd i
  exact LinearMap.congr_fun e z

include sd in
/-- If every central simple has self-dual restriction, duality fixes the entire
integral center of the Grothendieck ring. -/
theorem dual_fixed_of_central (x : K) (hx : ∀ i : SimpleClass C, of i.rep * x = x * of i.rep) :
    (dualHom k x).unop = x := by
  let _ := SimpleClass.fintype k C
  let B := semisimpleBasedRingData k (IsMultifusionCategory.semisimple (C:=C) k)
  have fixed (t : K) : (dualHom k (B.centralAverage t)).unop = B.centralAverage t := by
    obtain ⟨y,e⟩ := exists_centralForget_average k t
    exact e ▸ forget_self_dual k sd y
  have p : B.centralAverage x = x * B.centralAverage 1 := by
    rw [BasedRingData.centralAverage,BasedRingData.centralAverage,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_one,←mul_assoc,show B.basis i = of i.rep from compositionBasis_apply k i,hx]
  apply B.mul_centralAverage_one_injective
  have t := fixed x
  rw [p,map_mul,MulOpposite.unop_mul,fixed 1] at t
  exact ((Subring.mem_center_iff.mp (B.centralAverage_mem_center 1)) _).trans t

end
end CatLib.GrothendieckRing
