/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 09:50:02 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Spectrum.OddSquare
public import CatLib.FusionCategory.NearIntegral.Spectrum.FourthTest
public import CatLib.FusionCategory.NearIntegral.Spectrum.OrdinaryProduct
public import CatLib.FusionCategory.NearIntegral.Spectrum.Overlap

/-! # Self-dual simples and the pure exceptional part of the center -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 215000
set_option synthInstance.maxSize 4096
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)


namespace Spectrum
open ModularDimension
variable {p} {m : ℤ} {z : SimpleClass (Center C)}
local notation "A" => fun j : SimpleClass (Center C) => ordinaryMass ρ (SimpleClass.rep j).1
local notation "B" => fun j : SimpleClass (Center C) => (coeff j ρ : ℤ)
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1
local notation "u" => fusionUnitClass (C:=Center C) ℂ


namespace Column
variable (W : Column ρ p m z)
local notation "r" => ribbonCenterOfSpherical ℂ p W.hs

local notation "dual" => fusionDualClass (C:=Center C) ℂ
local notation "S" => (r).sMatrix ℂ
local notation "g" => fun j : L => (fusionMultiplicity ℂ z.rep z.rep (SimpleClass.rep j) : ℤ)
local notation "H" => Module.finrank ℂ (z.rep ⊗ z.rep ⟶ z.rep ⊗ z.rep)
local notation "sign" => fun j : L => if A j = 0 then (-1:ℤ) else 1

include W h
theorem square_indicator (odd : Odd (κ:ℤ)) (i : L) :
    g i = if dual i = i then 1 else 0 := by
  dsimp only
  rw [W.odd_square h odd]
  have t : Nonempty (i.rep ≅ (i.repᘁ : Center C)) ↔ dual i = i := by
    let := simple_rightDual ℂ i.rep
    constructor
    · rintro ⟨e⟩
      simpa only [fusionDualClass,SimpleClass.of_rep] using SimpleClass.of_eq_iff.mpr ⟨e.symm⟩
    · intro e
      exact ⟨eqToIso (congrArg SimpleClass.rep e.symm) ≪≫ SimpleClass.repOfIso _⟩
  simp [t]

omit h in
private theorem fixed_iff (i : L) : dual i = i ↔ ∀ j : L, S i (dual j) = S i j := by
  have eq (j : L) : S i (dual j) = S (dual i) j := by
    rw [sMatrix_dual_left,sMatrix_dual_right]
  simp_rw [eq]
  refine ⟨fun e => by rw [e]; simp,fun v => ?_⟩
  by_contra ne
  have o := sMatrix_orthogonality (r) (centerRibbon_isModular p W.hs) (dual i) i
  rw [ite_eq_right ne] at o
  conv_lhs at o =>
    arg 2; ext j; lhs; rw [v j]
  rw [sMatrix_orthogonality (r) (centerRibbon_isModular p W.hs),ite_eq_left rfl,
    ← W.square] at o
  exact pow_ne_zero 2 (sphericalGlobalDimension_ne_zero p W.hs) o

variable {π : Equiv.Perm (SimpleClass (Center C))}
  (move : ∀ j i, pivotalDimension ℂ p z.rep.1 * W.σ ((ribbonCenterOfSpherical ℂ p W.hs).sMatrix ℂ j i)
    = (if ordinaryMass ρ (SimpleClass.rep j).1 = 0 then -1 else 1) *
      (ribbonCenterOfSpherical ℂ p W.hs).sMatrix ℂ (π j) i)
include move
theorem square_fixed (odd : Odd (κ:ℤ)) (i : L) : g (π i) = g i := by
  have nz : (if A i = 0 then (-1:ℂ) else 1) ≠ 0 := by split <;> norm_num
  have eq : dual (π i) = π i ↔ dual i = i := by
    rw [W.fixed_iff,W.fixed_iff]
    refine forall_congr' fun j => ?_
    rw [← mul_right_inj' nz,← move,← move,mul_right_inj' (W.nz z),W.σ.injective.eq_iff]
  rw [W.square_indicator h odd,W.square_indicator h odd,eq]


omit move
local notation "Y" => (univ.filter fun j : L => dual j = j)
local notation "X" => (univ.filter fun j : L => dual j = j ∧ A j = 0)

theorem selfdual_count (odd : Odd (κ:ℤ)) : (H : ℤ) = ((Y).card:ℤ) := by
  have w := hom_finrank_map_eq_sum_simples ℂ (𝟭 (Center C))
    (z.rep ⊗ z.rep) (z.rep ⊗ z.rep)
  dsimp only [Functor.id_obj] at w
  rw [w,Nat.cast_sum,← sum_boole]
  refine sum_congr rfl fun j _ => ?_
  rw [← simple_hom_finrank_swap ℂ j.rep,Nat.cast_mul]
  change g j * g j = _
  rw [W.square_indicator h odd]
  split <;> simp

theorem half_selfdual (odd : Odd (κ:ℤ)) : ((Y).card:ℤ) = 2*((X).card:ℤ) := by
  obtain ⟨π,_,_,_,perm⟩ := W.signed_rows h
  have o := W.signed_overlap h perm
  rw [← sum_boole,← sum_boole,mul_sum]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ o
  refine sum_congr rfl fun j _ => ?_
  rw [W.square_fixed h perm odd,W.square_indicator h odd]
  by_cases d : dual j = j <;> by_cases a : A j = 0 <;>
    simp only [d,a,ite_true,ite_false,and_true,and_false] <;> norm_num


local notation "J" => fun i : L => 2*B i - m*A i

theorem selfdual_mass (odd : Odd (κ:ℤ)) : 2 * (∑ i ∈ X, B i) = N + 3 := by
  have one := (W.odd_parameter h odd).1
  have total : (∑ i : L, g i * J i) = N + 3 := by
    obtain ⟨a,b⟩ := W.product_masses h z
    rw [(W.masses h).1,(W.masses h).2,one] at a
    rw [(W.masses h).2] at b
    have e (i : L) : g i * J i = m*(g i * A i)-2*(g i*(m*A i-B i)) := by ring
    simp_rw [e,sum_sub_distrib,← mul_sum,a,b,one]
    ring
  obtain ⟨π,_,_,ae,perm⟩ := W.signed_rows h
  have pair (i : L) : J i + J (π i) = if A i = 0 then 4*B i else 0 := by
    have v := perm i (u)
    simp only [sMatrix_swap (r) _ (u),sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,
      W.dim_eq] at v
    rw [show D z * W.σ (D i) = _ from W.decomp_move h i,
      decomp h p (π i)] at v
    dsimp only at v ⊢
    split_ifs at v ⊢ with t
    · rw [neg_one_mul,neg_add,← Int.cast_neg,← neg_mul,← Int.cast_neg] at v
      have b := (W.independent v).2
      dsimp only at ae
      rw [t,mul_zero] at b
      rw [← ae i,t,mul_zero]
      omega
    · rw [one_mul] at v
      have b := (W.independent v).2
      dsimp only at ae
      rw [← ae i]
      omega
  have moved := Equiv.sum_comp π (fun i => g i * J i)
  have eq : 4*(∑ i ∈ X, B i) = 2*(N+3) := by
    rw [← total,two_mul,sum_filter,mul_sum]
    conv_rhs =>
      rhs; rw [← moved]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [W.square_fixed h perm odd,← mul_add,pair,W.square_indicator h odd]
    by_cases d : dual i = i <;> by_cases a : A i = 0 <;> simp [d,a]
  omega

end Column
end Spectrum
end CatLib.IsNearIntegralAt
