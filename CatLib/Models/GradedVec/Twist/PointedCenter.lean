/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:52:42 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.CentralLines
public import CatLib.FusionCategory.Pointed.UnitCount
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.Models.GradedVec.Twist.Dimension
public import CatLib.GroupTheory.CharacterCount
public import CatLib.GroupTheory.AlternationSurjective

/-! # When the twisted center is pointed -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive
  centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}

namespace CentralLine
variable (h : IsAssociatorCocycle ω)
local notation "V" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)

@[simp] theorem z_one : (1 : CentralLine h).z = 1 := (degree h).map_one

theorem mem_range (z : G) :
    z ∈ (degree h).range ↔ (∀ x, z*x=x*z) ∧
      ∃ c : G → kˣ, ∀ x y, c x * c y = doubleTheta ω z x y * c (x*y) := by
  constructor
  · rintro ⟨P,rfl⟩
    exact ⟨P.central,P.c,P.law⟩
  · rintro ⟨p,c,s⟩
    exact ⟨⟨z,c,p,s⟩,rfl⟩

theorem full_range_iff : (degree h).range = ⊤ ↔ IsMulCommutative G ∧ IsSoft ω := by
  simp only [Subgroup.eq_top_iff',mem_range,forall_and,IsSoft]
  exact and_congr (isMulCommutative_iff.symm) Iff.rfl

/-- Divide by the scalar of the unit so that no normalization of ω is needed. -/
def kernelCharacter (P : (degree h).ker) : G →* kˣ :=
  MonoidHom.mk' (fun x => P.val.c x / (1 : CentralLine h).c x) (by
    intro x y
    have e : P.val.z = 1 := P.property
    rw [div_mul_div_comm,P.val.law,(1 : CentralLine h).law,e,z_one,mul_div_mul_left_eq_div])

/-- The character group identifies with the kernel of the degree map. -/
def kernelEquiv : (degree h).ker ≃* (G →* kˣ) := by
  refine MulEquiv.ofBijective (MonoidHom.mk' (kernelCharacter h) ?_) ?_
  · intro P Q
    apply MonoidHom.ext
    intro x
    change (P.val * Q.val).c x / (1 : CentralLine h).c x =
      P.val.c x / (1 : CentralLine h).c x * (Q.val.c x / (1 : CentralLine h).c x)
    have e : P.val.z = 1 := P.property
    have f : Q.val.z = 1 := Q.property
    have u := c_mul (1 : CentralLine h) 1 x
    rw [one_mul,z_one] at u
    rw [c_mul,e,f,div_mul_div_comm]
    apply Additive.ofMul.injective
    replace u := congrArg Additive.ofMul u
    simp only [ofMul_mul,ofMul_div] at u ⊢
    linear_combination (norm := abel) -u
  · constructor
    · intro P Q eq
      have e : P.val.z = 1 := P.property
      have f : Q.val.z = 1 := Q.property
      refine Subtype.ext (CentralLine.ext (e.trans f.symm) ?_)
      funext x
      exact div_left_inj.mp (show P.val.c x / (1 : CentralLine h).c x =
        Q.val.c x / (1 : CentralLine h).c x from DFunLike.congr_fun eq x)
    · intro χ
      let P : CentralLine h := ⟨(1 : CentralLine h).z,
        fun x => χ x * (1 : CentralLine h).c x,(1 : CentralLine h).central,by
          intro x y
          rw [mul_mul_mul_comm,(1 : CentralLine h).law,map_mul]
          ac_rfl⟩
      refine ⟨⟨P,z_one h⟩,?_⟩
      apply MonoidHom.ext
      intro x
      exact mul_div_cancel_right (χ x) ((1 : CentralLine h).c x)

theorem card_units :
    Nat.card (Skeleton (Z))ˣ = Nat.card (G →* kˣ) * Nat.card (degree h).range := by
  rw [← Nat.card_congr (equiv h),← Nat.card_congr (kernelEquiv h).toEquiv]
  exact (Subgroup.card_ker_mul_card_range _).symm

variable [Finite G] [IsAlgClosed k] [CharZero k]

theorem card_units_mul_index :
    Nat.card (Skeleton (Z))ˣ * (Nat.card (commutator G) * (degree h).range.index) =
      Nat.card G ^ 2 := by
  rw [card_units,mul_mul_mul_comm,character_count,mul_comm (Nat.card (degree h).range),
    Subgroup.index_mul_card,pow_two]

/-- Davydov–Simmons, Corollary 2.2.3. -/
theorem pointed_iff : IsPointedTensorCategory (C := Z) ↔ IsMulCommutative G ∧ IsSoft ω := by
  let := Fintype.ofFinite G
  let := fusionCategory_center k (V)
  let := FusionCategory.ofExisting k (Z)
  refine (pointed_iff_card_units (C := Z) k).trans ?_
  rw [globalFPDim_center k,TwistedGradedVec.globalFPDim,
    ← Nat.card_eq_fintype_card,← Nat.cast_pow,Nat.cast_inj]
  have e := card_units_mul_index h
  have nz : Nat.card (Skeleton (Z))ˣ ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    exact (pow_ne_zero 2 Nat.card_pos.ne') e.symm
  have one (a b : ℕ) : a*b = 1 ↔ a = 1 ∧ b = 1 := by
    refine ⟨fun p => ⟨Nat.eq_one_of_dvd_one ⟨b,p.symm⟩,
      Nat.eq_one_of_dvd_one ⟨a,p.symm.trans (mul_comm a b)⟩⟩,?_⟩
    rintro ⟨rfl,rfl⟩
    rfl
  rw [← e,eq_comm,mul_eq_left₀ nz,one,Subgroup.card_eq_one,
    commutator_eq_bot_iff,Subgroup.index_eq_one,full_range_iff,and_self_left]

end CentralLine

/-- The pointed twisted centers are exactly those indexed by soft classes. -/
theorem ScalarH3.mem_soft_iff_pointed {B : Type u} [CommGroup B] [Finite B]
    [IsAlgClosed k] [CharZero k] {α : B → B → B → kˣ} (h : IsAssociatorCocycle α) :
    Multiplicative.ofAdd h.cohomologyClass ∈ soft B kˣ ↔
      IsPointedTensorCategory (C := Center (TwistedGradedVec α h)) := by
  let := rootableByUnitsOfIsAlgClosed k
  rw [mem_soft h,CentralLine.pointed_iff h,and_iff_right (by infer_instance)]

end CatLib
