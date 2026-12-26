/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:26:44 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.HigherIndicators.Index
public import CatLib.HopfAlgebra.HigherIndicators.CharacterDegree

/-! # The spectral index divides both the order and the exponent -/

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
local notation "p" => BasedRingData.returnPeriod (B) (x₀)

open HigherIndicator Module
local notation "Λ₀" => HigherIndicator.integral k H
local notation "ε₀" => Bialgebra.counitAlgHom k H

section
omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] [FiniteDimensional k H]

omit [IsSemisimpleRing H] in
theorem tensor_character (Y : C) :
    character k (X ⊗ Y).ρ = character k X.ρ * character k Y.ρ := by
  apply WithConv.ext
  ext h
  let r := ℛ k h
  rw [r.convMul_apply]
  change LinearMap.trace k (X.V ⊗[k] Y.V) (X.tensorAction Y (comul (R := k) h)) = _
  rw [← r.eq,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorAction_tmul,LinearMap.trace_tensorProduct']
  rfl

omit [IsSemisimpleRing H] in
theorem power_character (n : ℕ) : character k ((P) n).ρ = character k X.ρ ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    apply WithConv.ext
    ext h
    change LinearMap.trace k k (counit (R := k) h • (1 : Module.End k k)) = counit (R := k) h
    rw [map_smul,LinearMap.trace_one,finrank_self,Nat.cast_one,smul_eq_mul,mul_one]
  | succ n ih =>
    rw [tensorPowerObject,tensor_character,ih,pow_succ']

theorem average : LinearMap.IsProj (LinearMap.range (X.ρ (Λ₀))) (X.ρ (Λ₀)) := by
  refine ⟨fun v => ⟨v,rfl⟩,?_⟩
  rintro _ ⟨w,rfl⟩
  exact DFunLike.congr_fun ((map_mul X.ρ _ _).symm.trans
    (congrArg X.ρ (integral_mul_self k H))) w

/-- A unit morphism corresponds to an invariant vector by evaluation at one. -/
def unitEquiv : (𝟙_ (C) ⟶ X) ≃ₗ[k] LinearMap.range (X.ρ (Λ₀)) where
  toFun f := ⟨f.hom.hom (1 : k),f.hom.hom (1 : k),by
    rw [← f.comm]
    change f.hom.hom ((ε₀) (Λ₀) * 1) = _
    rw [integral_norm,mul_one]⟩
  invFun v := ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k X.V v.val),by
    intro a t
    change k at t
    change ((ε₀) a * (t : k)) • v.val = X.ρ a (t • v.val)
    have fixed : X.ρ a v.val = (ε₀) a • v.val := by
      obtain ⟨w,hw⟩ := v.property
      rw [← hw]
      change (X.ρ a * X.ρ (Λ₀)) w = _
      rw [← map_mul,(show a * (Λ₀) = _ from integral_mem k H a),map_smul]
      rfl
    rw [map_smul,fixed,smul_smul,mul_comm]⟩
  left_inv f := by
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    change k at t
    change t • f.hom.hom (1 : k) = f.hom.hom t
    rw [← map_smul]
    exact congrArg f.hom.hom (mul_one t)
  right_inv v := Subtype.ext (one_smul k v.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

variable [CharZero k]

omit [Fintype (SimpleClass (FiniteModuleRep k H))] [IsAlgClosed k] in
theorem mult_hom (n : ℕ) :
    mult k X.ρ n = finrank k (𝟙_ (C) ⟶ (P) n) := by
  apply Nat.cast_injective (R := k)
  rw [mult_cast,← power_character,(unitEquiv k ((P) n)).finrank_eq,← (average k ((P) n)).trace]
  rfl

theorem tau_mult (n : ℕ) : (B).tau ((x₀)^n) = (mult k X.ρ n : ℤ) := by
  rw [(B).tau_eq_unit_coord (u := fusionUnitClass k) (fusionClassBasis_unit k),
    Module.Basis.coord_apply,← fusionObjectClass_power,fusionObjectClass_coord,mult_hom]
  exact congrArg Nat.cast (LinearEquiv.finrank_eq
    (Linear.homCongr k (fusionUnitClassRepIso k) (Iso.refl ((P) n))))

variable [Nontrivial X.V]

theorem index_dvd_iff {a : ℕ} : a ∣ tensorIndex k X ↔ ∀ n, mult k X.ρ n ≠ 0 → a ∣ n := by
  rw [index_eq,(B).dvd_period]
  simp only [tau_mult,Int.natCast_ne_zero]

theorem index_dvd_order : tensorIndex k X ∣ moduleOrder k X.ρ :=
  (index_dvd_iff k X).mp dvd_rfl _ (order_spec k X.ρ).2.ne'

theorem index_dvd_moduleExponent : tensorIndex k X ∣ moduleExponent k X.ρ :=
  (index_dvd_iff k X).mp dvd_rfl _ (exponent_mult k X.ρ).ne'

theorem index_dvd_exponent : tensorIndex k X ∣ HopfExponent.exponent k H :=
  (index_dvd_moduleExponent k X).trans (moduleExponent_dvd k X.ρ)

end CatLib.HopfImage
