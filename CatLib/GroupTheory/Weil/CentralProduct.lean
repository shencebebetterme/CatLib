/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 06:51:03 +08:00
-/
module

public import CatLib.GroupTheory.Weil.Heisenberg

/-! # Central product presentation and irreducibility of the Heisenberg representation -/

@[expose] public section
noncomputable section
namespace CatLib.BinarySymplectic.Weil
open Multiplicative Module Isocategorical SemidirectProduct
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (Y : Type) [AddCommGroup Y] [Module (ZMod 2) Y]
local notation "V" => Space Y
local notation "H" => Y → ℂ
local notation "E" => Module.End ℂ (H)

variable [FiniteDimensional (ZMod 2) Y]
local notation "p" => hyperbolic Y
local notation "Sp" => BinarySymplectic.symplectic (hyperbolic Y)
local notation "D" => BinarySymplectic.datum (hyperbolic Y)
local notation "X" => BinarySymplectic.character (hyperbolic Y)
local notation "Q" => BinarySymplectic.linearPart (hyperbolic Y)

local notation "S" => system Y
local notation "T" => APs Y
local notation "L" => BinarySymplectic.projection (hyperbolic Y) (system Y)

local notation "C₄" => rootsOfUnity 4 ℂ
local notation "B" => Heis Y

theorem rho_irreducible (U : Submodule ℂ (H))
    (h : ∀ v f, f ∈ U → rho Y v f ∈ U) (hn : U ≠ ⊥) : U = ⊤ := by
  obtain ⟨f,hf,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨y,hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra! e
    exact n (funext e)
  have all (A : E) : A f ∈ U := by
    let : Finite Y := Finite.of_equiv _ (Module.finBasis (ZMod 2) Y).equivFun.toEquiv.symm
    let : Fintype (V) := Fintype.ofFinite _
    rw [← (basis Y).sum_repr A,LinearMap.sum_apply]
    apply U.sum_mem
    intro v _
    rw [LinearMap.smul_apply,basis_apply]
    exact U.smul_mem _ (h _ _ hf)
  rw [Submodule.eq_top_iff']
  intro g
  have h' := all ((LinearMap.proj y : (H) →ₗ[ℂ] ℂ).smulRight ((f y)⁻¹ • g))
  change f y • (f y)⁻¹ • g ∈ U at h'
  rwa [smul_inv_smul₀ hy] at h'

theorem irreducible (U : Submodule ℂ (H))
    (h : ∀ x f, f ∈ U → representation Y x f ∈ U) (hn : U ≠ ⊥) : U = ⊤ := by
  apply rho_irreducible Y U _ hn
  intro v f hf
  have e := h (sectionV Y v) f hf
  change ((1 : ℂ) • rho Y v) f ∈ U at e
  rwa [one_smul] at e

def binary : Subgroup (B) where
  carrier := {x | x.z.val^2 = 1}
  one_mem' := one_pow _
  mul_mem' {x y} hx hy := by
    change (x.z.val*y.z.val*J Y x.v y.v)^2 = 1
    rw [mul_pow,mul_pow,show x.z.val^2 = 1 from hx,show y.z.val^2 = 1 from hy,
      J_sq,one_mul,one_mul]
  inv_mem' {x} hx := by
    change ((x.z.val*J Y x.v⁻¹ x.v)⁻¹)^2 = 1
    rw [inv_pow,mul_pow,show x.z.val^2 = 1 from hx,J_sq,one_mul,inv_one]

local notation "Z₄" => Multiplicative (ZMod 4)

def iUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem primitive : IsPrimitiveRoot iUnit 4 :=
  IsPrimitiveRoot.coe_units_iff.mp Complex.isPrimitiveRoot_I

def cyclic : (Z₄) ≃* (C₄) :=
  (AddEquiv.toMultiplicative primitive.zmodEquivZPowers).trans
    (MulEquiv.subgroupCongr primitive.zpowers_eq)

theorem cyclic_nat (n : ℕ) : (cyclic (ofAdd (n : ZMod 4))).val = iUnit^n :=
  congrArg (fun a => (Additive.toMul a).val) (primitive.zmodEquivZPowers_apply_coe_nat n)

theorem cyclic_two : (cyclic (ofAdd 2)).val = -1 := by
  have e := cyclic_nat 2
  rw [Nat.cast_ofNat] at e
  rw [e]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val]; exact Complex.I_sq)

def combine : (binary Y × Z₄) →* (B) :=
  MonoidHom.mk' (fun x => x.1.val * central Y (cyclic x.2)) fun x y => by
    change x.1.val*y.1.val*central Y (cyclic (x.2*y.2)) = _
    have e := (Subgroup.mem_center_iff.mp ((center_iff Y (central Y (cyclic x.2))).mpr rfl)) y.1.val
    rw [map_mul,map_mul,← mul_assoc,mul_assoc x.1.val,e,← mul_assoc,mul_assoc]

theorem onto : Function.Surjective (combine Y) := by
  intro x
  refine ⟨(⟨sectionV Y x.v, one_pow _⟩, cyclic.symm x.z),?_⟩
  change sectionV Y x.v * central Y (cyclic (cyclic.symm x.z)) = x
  rw [MulEquiv.apply_symm_apply,
    Subgroup.mem_center_iff.mp ((center_iff Y (central Y x.z)).mpr rfl),decompose]

def minus : binary Y :=
  ⟨central Y (cyclic (ofAdd 2)), by
    change (cyclic (ofAdd 2)).val ^ 2 = 1
    rw [cyclic_two,neg_one_sq]⟩

theorem kernel (x : binary Y × Z₄) :
    x ∈ (combine Y).ker ↔ x = 1 ∨ x = (minus Y, ofAdd 2) := by
  rw [MonoidHom.mem_ker]
  have e2 : cyclic (ofAdd 2) * cyclic (ofAdd 2) = 1 := by
    rw [← map_mul,show (ofAdd (2 : ZMod 4)) * ofAdd 2 = 1 by decide,map_one]
  constructor
  · intro e
    change x.1.val * central Y (cyclic x.2) = 1 at e
    have h := eq_inv_of_mul_eq_one_left e
    have q : (x.1.val.z.val : ℂ)^2 = 1 := by
      rw [← Units.val_pow_eq_pow_val,show x.1.val.z.val^2 = 1 from x.1.property,Units.val_one]
    rw [← map_inv] at h
    rw [h] at q
    change (((cyclic x.2)⁻¹).val : ℂ)^2 = 1 at q
    have f : x.2⁻¹ = 1 ∨ x.2⁻¹ = ofAdd 2 := by
      rcases sq_eq_one_iff.mp q with r | r
      · left
        apply cyclic.injective
        rw [map_one,map_inv]
        exact Subtype.ext (Units.ext r)
      · right
        apply cyclic.injective
        rw [map_inv]
        apply Subtype.ext
        rw [cyclic_two]
        exact Units.ext r
    rcases f with a|a
    · left
      rw [← map_inv,a,map_one,map_one] at h
      exact Prod.ext (Subtype.ext h) (inv_eq_one.mp a)
    · right
      rw [← map_inv,a] at h
      exact Prod.ext (Subtype.ext h) ((inv_eq_iff_eq_inv.mp a).trans (show (ofAdd (2 : ZMod 4))⁻¹ = ofAdd 2 by decide))
  · rintro (rfl|rfl)
    · exact map_one _
    · change central Y (cyclic (ofAdd 2)) * central Y (cyclic (ofAdd 2)) = 1
      rw [← map_mul,e2,map_one]

def centralProduct : ((binary Y × Z₄) ⧸ (combine Y).ker) ≃* (B) :=
  QuotientGroup.quotientKerEquivOfSurjective (combine Y) (onto Y)

theorem central_character :
    representation Y (central Y (cyclic (ofAdd 1))) = Complex.I • (1 : E) := by
  have e := cyclic_nat 1
  rw [Nat.cast_one,pow_one] at e
  change ((cyclic (ofAdd 1)).val : ℂ) • rho Y 1 = _
  rw [e,rho_one]
  rfl

end CatLib.BinarySymplectic.Weil
