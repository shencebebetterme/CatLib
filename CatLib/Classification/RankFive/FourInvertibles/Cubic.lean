/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:20:52 +08:00
-/
module

public import CatLib.Classification.RankFive.FourInvertibles.Trace
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureBalance
public import CatLib.FusionCategory.NearIntegral.Spectrum.Lifts

/-! # A nontrivial central lift from the cubic coefficient

Suppose the sole ordinary central simple were the tensor unit. The
trace estimate forces the cubic coefficient to be one. Thus every
non-extreme pair is balanced. The exact formula for the square then
forces every exceptional multiplicity to be even. After removing the
two extreme contributions, the ordinary squares would sum to 30,
a multiple of four. This replaces the separate case analysis of the
induced columns in the C₄ + 8 obstruction of S. Palcoux, hexagon
2611.00986v3, §7.2, p. 15.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.FourInvertibles
open CategoryTheory MonoidalCategory FusionCenter FusionCenter.Restriction
open ClosedSimpleClasses IsNearIntegralAt IsNearIntegralAt.Spectrum
open IsNearIntegralAt.Spectrum.Column InducedUnit CharacterProjector Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center BraidedFusionCategory.ofExisting
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
open ModularDimension SelfDualSphericalization
set_option maxRecDepth 5000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C}
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "U" => fusionUnitClass (C := C) ℂ
local notation "u" => fusionUnitClass (C := Center C) ℂ
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
local notation "A" => (fun j : L => ordinaryMass ρ (SimpleClass.rep j).1)
local notation "B" => (fun j : L => (coeff j ρ : ℤ))
variable [Fintype (SimpleClass (Center C))] {p : PivotalStructure C}
    {z : SimpleClass (Center C)}
    (h : IsNearIntegralAt ℂ ρ) (four : (∑ i ∈ univ.erase ρ, (fusionMultiplicity ℂ i.rep ρ.rep ρ.rep : ℤ) ^ 2 : ℤ) = 4) (W : Column ρ p 2 z)
local notation "w" => weight ρ
local notation "K" => (fun i : L => traceValue 4 2 (A i) (B i))
local notation "F" => fusionMultiplicity ℂ z.rep z.rep z.rep
include h four W

theorem cubic_upper (one : ∑ i : L, w i = 1) : (F) = 1 := by
  have ss := W.ordinary_squares h
  have sum := W.exact_moment h
  rw [four] at ss
  rw [four,W.self_dual] at sum
  obtain ⟨π,pair⟩ := W.signed
  have le (i : L) : A i ^ 2 * K i ≤ A i ^ 2 + 15*(w i + w (π i)) := by
    have ha := ordinary_nonneg (ρ := ρ) i
    rw [weight_eq,weight_eq]
    rcases ha.eq_or_lt with e | pos
    · have zero := (W.pure h i _ (pair i) e.symm).2
      rw [← e,zero]
      simp
    have t := (W.trace_eq h i pos).2
    rw [four] at t
    obtain ⟨a,b⟩ := W.pair_of_pos h i _ (pair i) pos
    have sm : A i ^ 2 ≤ 32 :=
      (single_le_sum (f := fun l : L => A l ^ 2) (fun l _ => sq_nonneg _)
        (mem_univ i)).trans (by rw [ss]; norm_num)
    rw [← a,← b]
    exact trace_bound ha (Int.natCast_nonneg _) sm (by have hn : 0 ≤ B (π i) := Int.natCast_nonneg _; omega) t
  have s := sum_le_sum (s := univ) (fun i _ => le i)
  rw [sum_add_distrib,← mul_sum,sum_add_distrib,ss,Equiv.sum_comp π (w),one,← sum] at s
  have := W.positive h
  omega

omit four in
private theorem weight_zero (one : ∑ i : L, w i = 1) (i : L) (hi : i ≠ u) :
    B i ≠ 0 := by
  have vac : A (u) = 1 ∧ B (u) = 0 := W.independent (by
    rw [← decomp h p (u)]
    simpa using IsNearIntegralAt.Spectrum.Column.unit (p:=p) (C:=C))
  rw [← add_sum_erase _ _ (mem_univ (u)),weight_eq,ite_eq_left vac.2,vac.1,one_pow,
    add_eq_left] at one
  have nz (l : L) (_ : l ∈ univ.erase (u)) : 0 ≤ w l := by
    rw [weight_eq]
    split <;> positivity
  have z := (sum_eq_zero_iff_of_nonneg nz).mp one i (mem_erase.mpr ⟨hi,mem_univ i⟩)
  intro b
  rw [weight_eq,ite_eq_left b,sq_eq_zero_iff] at z
  apply W.nz i
  change pivotalDimension ℂ p i.rep.1 = 0
  rw [decomp h p i]
  simp only [z,b]
  simp

theorem mass_ne_one {S : ClosedSimpleClasses ℂ C} (mem : ∀ i, S.mem i ↔ i ≠ ρ) :
    (∑ i : L, w i) ≠ 1 := by
  intro one
  have mass : N * ((F) : ℤ) = 2^2 * ∑ i : L, w i := by
    rw [four,cubic_upper h four W one,one]
    norm_num
  have extreme := W.extreme_of_mass h mass
  let T := S.tensorPreimage (Center.forget C)
  have any (j : L) : T.centralizer.mem j := by
    by_contra ne
    have eq := W.ordinary_link mem j
    rw [ite_eq_right ne,sum_eq_single_of_mem (u) (mem_univ _)] at eq
    · have vac : B (u) = 0 := (W.independent (a:=A (u)) (b:=B (u)) (c:=1) (d:=0) (by
        rw [← decomp h p (u)]
        simpa using IsNearIntegralAt.Spectrum.Column.unit (p:=p) (C:=C))).2
      rw [ite_eq_left vac,IsNearIntegralAt.Spectrum.Column.unit,one_mul,sMatrix_swap,
        sMatrix_vacuum,ribbonTrace_id_eq_ribbonSimpleDimension,W.dim_eq] at eq
      exact W.nz j eq
    intro i _ hi
    exact ite_eq_right (weight_zero h W one i hi)
  have even (i : L) : 2 ∣ B i := by
    have sc := W.square_coefficient h mem extreme i
    rw [ite_eq_left (any i),four,one] at sc
    omega
  obtain ⟨π,pair⟩ := W.signed
  have dv (i : L) : 4 ∣ (A i ^ 2 - w i - w (π i)) := by
    rw [weight_eq,weight_eq]
    rcases (ordinary_nonneg (ρ:=ρ) i).eq_or_lt with e|pos
    · have zero := (W.pure h i _ (pair i) e.symm).2
      simp [← e,zero]
    obtain ⟨a,b⟩ := W.pair_of_pos h i _ (pair i) pos
    rw [← a,← b]
    by_cases v : B i = 0
    · rw [ite_eq_left v,sub_self,ite_eq_right (show 2 * A i - B i ≠ 0 by omega)]; simp
    rw [ite_eq_right v,sub_zero]
    by_cases t : 2 * A i - B i = 0
    · rw [ite_eq_left t,sub_self]; simp
    rw [ite_eq_right t,sub_zero]
    have bal := ((extreme i pos).resolve_left v).resolve_left t
    have bal := ((extreme i pos).resolve_left v).resolve_left t
    obtain ⟨k,j⟩ := even i
    have k2 : A i = 2*k := by omega
    exact ⟨k^2,by rw [k2];ring⟩
  have ss := W.ordinary_squares h
  have e := dvd_sum (s := univ) (fun i _ => dv i)
  rw [sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp π (w),ss,one,four] at e
  norm_num at e

end CatLib.RankFive.FourInvertibles
