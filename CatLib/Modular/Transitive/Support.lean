/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:37:35 +08:00
-/
module

public import CatLib.Modular.Transitive.Factors

/-! # Prime factors are recovered from the orders of their twists -/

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

namespace Action
variable (h : Action r)
include h

theorem factor_support {A : Sub} (p : Prime A) (i : L) :
    i ∈ A ↔ t i ^ factorLevel r A = 1 := by
  let q := factorLevel r A
  let g (j : SimpleClass A.Category) := (A.simpleEquiv j).val
  have per (j : SimpleClass A.Category) : t (g j) ^ q = 1 := by
    unfold g
    rw [factor_twist]
    exact (ribbonTwistLevel_dvd_iff _ _).mp (dvd_refl _) _
  constructor
  · intro hi
    obtain ⟨j,e⟩ := A.simpleEquiv.surjective ⟨i,hi⟩
    exact (show g j = i from congrArg Subtype.val e) ▸ per j
  intro hi
  obtain ⟨m,hm⟩ := factor_dvd r A
  obtain ⟨M⟩ := (h.factor_model p).2
  have prime : Nat.Prime q := M.prime
  have large : 5 ≤ q := M.large
  have rank : Fintype.card (SimpleClass A.Category) = q/2 := by
    have card : Fintype.card (SimpleClass A.Category) = (q-2)/2+1 :=
      (Fintype.card_congr M.label).symm.trans (Fintype.card_fin _)
    omega
  have cop : q.Coprime m := Nat.coprime_of_squarefree_mul (hm ▸ h.level_squarefree : Squarefree (factorLevel r A*m))
  obtain ⟨s,small,vals⟩ := h.short_spectrum prime hm
  let y (l : L) := (t l)⁻¹ ^ m
  have inj {a b : L} (ha : t a ^ q = 1) (hb : t b ^ q = 1) (e : y a = y b) : a = b := by
    apply h.twist_injective
    have nz : t b ≠ 0 := (Vafa.twistUnit ℂ r b).ne_zero
    unfold y at e
    rw [inv_pow,inv_pow,_root_.inv_inj] at e
    have dv : orderOf (t a / t b) ∣ q.gcd m := Nat.dvd_gcd
      (orderOf_dvd_of_pow_eq_one (by rw [div_pow,ha,hb,div_one]))
      (orderOf_dvd_of_pow_eq_one (by rw [div_pow,e,div_self (pow_ne_zero _ nz)]))
    rw [cop.gcd_eq_one] at dv
    exact (div_eq_one_iff_eq nz).mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one dv))
  let F : SimpleClass A.Category → s := fun j => ⟨y (g j),vals _⟩
  have finj : Function.Injective F := fun j k e => A.simpleEquiv.injective
    (Subtype.ext (inj (per j) (per k) (congrArg Subtype.val e)))
  have le := Fintype.card_le_of_injective F finj
  rw [Fintype.card_coe,rank] at le
  have bij := (Fintype.bijective_iff_injective_and_card F).mpr
    ⟨finj,by rw [rank,Fintype.card_coe];omega⟩
  obtain ⟨j,e⟩ := bij.2 ⟨y i,vals _⟩
  exact inj (per j) hi (congrArg Subtype.val e) ▸ (show g j ∈ A from (A.simpleEquiv j).2)

theorem distinct_levels : Set.InjOn (factorLevel r) {A : Sub | Prime A} := by
  intro A a B b e
  apply SetLike.ext
  intro i
  rw [h.factor_support a,h.factor_support b,e]

end Action

end CatLib.Transitive
