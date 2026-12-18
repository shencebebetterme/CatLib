/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:38:17 +08:00
-/
module

public import CatLib.Modular.Transitive.Factors
public import CatLib.FusionCategory.Grothendieck.TableCharacter

/-! # Cyclotomic powers realizing prescribed characters on the even factors -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter ClosedSimpleClasses
open scoped Classical ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
open Matrix AddChar
open scoped MatrixGroups
set_option maxHeartbeats 1300000
variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "D" => ∑ i : L, d i ^ 2
local notation "t" => twistScalar ℂ r

local notation "N" => ribbonTwistLevel r
local notation "ρ₀" => ProjGenLinGroup.mk
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "V" => ClosedSimpleClasses.trivial (C := C) ℂ



attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory

attribute [local instance] subBraided subLabels

namespace EvenData

theorem power (M : EvenData r) (i : L) :
    ∃ a : ℕ, Nat.Coprime N a ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ, (∀ z : ℂ, z^N = 1 → σ z = z^a) →
      ∀ j, σ (d j) = S i j / d i := by
  let := Fact.mk M.prime
  obtain ⟨m,rfl⟩ := M.label.surjective i
  let v := index N (N-2) m
  have large := M.large
  have nv : v ≠ 0 := index_ne (by omega) m
  have cop := ZMod.val_coe_unit_coprime (Units.mk0 v nv)
  refine ⟨v.val,cop.symm,fun σ act j => ?_⟩
  obtain ⟨l,rfl⟩ := M.label.surjective j
  have e (a : ZMod N) : σ (M.char a) = M.char (v*a) := by
    rw [act _ (by rw [← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero_eq_one]),
      ← map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val]
  have es (a : ZMod N) : σ (sine M.char a) = sine M.char (v*a) := by
    rw [sine,sine,map_sub,e,e,mul_neg,← mul_assoc,mul_comm v 2,mul_assoc]
  have two : (2:ZMod N) ≠ 0 := by
    have lt : 2 < N := by omega
    have e := (ZMod.natCast_eq_zero_iff 2 N).not.mpr (Nat.not_dvd_of_pos_of_lt (by decide) lt)
    simpa only [Nat.cast_ofNat] using e
  rw [M.dim,M.hopf,M.dim,map_div₀,es,es,mul_one,
    div_div_div_cancel_right₀ (sine_ne M.prim two one_ne_zero)]

theorem action (M : EvenData r) (modular : r.IsModular ℂ) : Action r := by
  refine ⟨modular,fun i => ?_⟩
  obtain ⟨a,cop,pow⟩ := M.power i
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos r) cop
  exact ⟨σ,pow σ act⟩

end EvenData

theorem factor_dim (r : RibbonStructure C) (A : Sub) (i : SimpleClass A.Category) :
    ribbonSimpleDimension (A.restrictRibbon r) i = ribbonSimpleDimension r (A.simpleEquiv i).1 := by
  have e := A.restrictRibbon_sMatrix r (fusionUnitClass ℂ) i
  rw [A.unit_label,sMatrix_vacuum_over] at e
  erw [sMatrix_vacuum_over ℂ (A.restrictRibbon r)] at e
  exact e

theorem Modeled.local_move {A : Sub} (m : Modeled r A) (χ : GrothendieckRing C →+* ℂ) :
    ∃ a : ℕ, (factorLevel r A).Coprime a ∧ ∀ σ : ℂ ≃ₐ[ℚ] ℂ,
      (∀ z : ℂ, z^factorLevel r A = 1 → σ z = z^a) →
      ∀ j ∈ A, σ (d j) = χ (simpleBasis ℂ j) := by
  obtain ⟨hm,⟨M⟩⟩ := m
  let := A.exactInclusion.1
  let := A.exactInclusion.2
  let Q := ModularDimension.pullCharacter A.property.ι χ
  obtain ⟨i,hi⟩ := characters_exhaustive (simpleBasis (C := A.Category) ℂ)
    (hopfLinkCharacter (A.restrictRibbon r))
    (hopfLinkCharacter_injective_of_isModular _ hm) rfl Q
  obtain ⟨a,cop,act⟩ := M.power i
  refine ⟨a,cop,fun σ pow j hj => ?_⟩
  obtain ⟨l,e⟩ := A.simpleEquiv.surjective ⟨j,hj⟩
  rw [← show (A.simpleEquiv l).val = j from congrArg Subtype.val e,← factor_dim,act σ pow,
    ← hopf,hi,simpleBasis_apply,simpleBasis_apply,GrothendieckRing.of_iso (A.underlyingRepIso l)]
  unfold Q ModularDimension.pullCharacter
  rw [GrothendieckRing.lift_of]
  rfl

end CatLib.Transitive
