/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:22:33 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.Generated

/-! # Detecting grouplikes on pairs of simple modules -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory MonoidalCategory Limits Coalgebra FiniteModuleRep
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsAlgClosed k] [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep k H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance : FusionCategory k (C) := semisimpleFusion k H
variable [Fintype (SimpleClass (FiniteModuleRep k H))]

variable (X : FiniteModuleRep k H)
local notation "B" => fusionBasedRingData («C» := FiniteModuleRep k H) k
local notation "b" => fusionClassBasis («C» := FiniteModuleRep k H) k
local notation "x₀" => fusionObjectClass k X
local notation "P" => tensorPowerObject X
local notation "G" => FiniteModuleRep.forget k H
local notation "S" => generated k X
local notation "Q" => quotient k (S)
local notation "E" => image k (S)
local notation "F" => fiber k (S)

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] in
theorem tensor_ext {Y Z : C} {W : Type u} [AddCommGroup W] [Module k W]
    {f g : Y.V ⊗[k] Z.V →ₗ[k] W}
    (h : ∀ (i j : SimpleClass (C)) (a : i.rep ⟶ Y) (c : j.rep ⟶ Z), a ≠ 0 → c ≠ 0 →
      ∀ (y : i.rep.V) (z : j.rep.V),
        f (a.hom.hom y ⊗ₜ[k] c.hom.hom z) = g (a.hom.hom y ⊗ₜ[k] c.hom.hom z)) : f = g := by
  apply TensorProduct.ext'
  intro y z
  let t := TensorProduct.mk k Y.V Z.V
  refine DFunLike.congr_fun (show f ∘ₗ t.flip z = g ∘ₗ t.flip z from ?_) y
  apply linear_ext k (Y := Y)
  intro i a ha v
  refine DFunLike.congr_fun (show f ∘ₗ t (a.hom.hom v) = g ∘ₗ t (a.hom.hom v) from ?_) z
  exact linear_ext k (Y := Z) fun j c hc => h i j a c ha hc v

local instance : FusionCategory k (S).Category := (S).fusionCategory
local instance : PreservesFiniteLimits (S).property.ι := (S).exactInclusion.1

theorem groupLike_of_simple {h : H} (unit : counit (R := k) h = 1)
    (pairs : ∀ i j : SimpleClass (C), (S).mem i → (S).mem j →
      ∀ (y : i.rep.V) (z : j.rep.V),
      (FiniteModuleRep.tensor i.rep j.rep).ρ h (y ⊗ₜ[k] z) = i.rep.ρ h y ⊗ₜ[k] j.rep.ρ h z) :
    IsGroupLikeElem k ((Q) h) := by
  refine ⟨(counit_restrict k (S) h).trans unit,?_⟩
  let := (fiber_exact k (S)).finite
  apply FiberEnd.tensor₂_ext k (F)
  intro Y Z y z
  refine (FiberEnd.comul_apply k (F) ((Q) h) (X := Y) (Y := Z) y z).trans ?_
  rw [TensorProduct.map_tmul]
  suffices (FiniteModuleRep.tensor Y.obj Z.obj).ρ h =
      TensorProduct.map (Y.obj.ρ h) (Z.obj.ρ h) by
    exact (DFunLike.congr_fun this (y ⊗ₜ[k] z)).trans (TensorProduct.map_tmul ..)
  apply tensor_ext k (Y := Y.obj) (Z := Z.obj)
  intro i j a c ha hc v w
  have e := (FiniteModuleRep.tensorMap a c).comm h (v ⊗ₜ[k] w)
  rw [pairs i j (Y.property i ⟨a,ha⟩) (Z.property j ⟨c,hc⟩)] at e
  erw [TensorProduct.map_tmul,← a.comm,← c.comm]
  exact e.symm

theorem tensor_of_groupLike {h : H} (hg : IsGroupLikeElem k ((Q) h))
    {Y Z : C} (hy : (S).property Y) (hz : (S).property Z) (y : Y.V) (z : Z.V) :
    (FiniteModuleRep.tensor Y Z).ρ h (y ⊗ₜ[k] z) = Y.ρ h y ⊗ₜ[k] Z.ρ h z := by
  let := (fiber_exact k (S)).finite
  let a : (S).Category := ⟨Y,hy⟩
  let c : (S).Category := ⟨Z,hz⟩
  have e := FiberEnd.comul_apply k (F) ((Q) h) (X := a) (Y := c) y z
  have eq : FiberEnd.comul k (F) ((Q) h) = (Q) h ⊗ₜ[k] (Q) h := hg.comul_eq_tmul_self
  rw [eq,TensorProduct.map_tmul] at e
  exact e.symm

theorem power_scalar {h : H} (hg : IsGroupLikeElem k ((Q) h)) {z : k}
    (hz : X.ρ h = z • 1) (n : ℕ) : ((P) n).ρ h = z ^ n • 1 := by
  induction n with
  | zero =>
    have e := (counit_restrict k (S) h).symm.trans hg.counit_eq_one
    apply LinearMap.ext
    intro r
    change k at r
    change counit (R := k) h * (r : k) = z ^ 0 * r
    rw [e,pow_zero]
  | succ n ih =>
    apply TensorProduct.ext'
    intro y w
    erw [tensor_of_groupLike k X hg (mem k X) (power_mem k X n),hz,ih,pow_succ']
    change (z • y) ⊗ₜ[k] (z^n • w) = (z*z^n) • (y ⊗ₜ[k] w)
    rw [← TensorProduct.smul_tmul',TensorProduct.tmul_smul,smul_smul]

end CatLib.HopfImage
