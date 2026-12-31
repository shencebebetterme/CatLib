/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:08:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NormalExtension
public import Mathlib.RingTheory.Localization.Integral

/-! # Detecting subgroups on the normalization -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine.Jets
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Polynomial
open scoped nonZeroDivisors
variable {R : Type} [CommRing R] [IsDomain R] {H : Subgroup (Deck R)} {g : Deck R}
local notation "K₀" => FractionRing R
local notation "L₀" => Sep R
local notation "S₀" => LiftRing R

def Fixed (H : Subgroup (Deck R)) (s : LiftRing R) : Prop :=
  ∀ h ∈ H, h • s = s

theorem clear_field (x : Sep R) :
    ∃ b : R, b ≠ 0 ∧ ∃ s : LiftRing R, s.val = algebraMap R (Sep R) b * x := by
  obtain ⟨a,m⟩ := (Algebra.IsIntegral.isIntegral (R := K₀) x).exists_multiple_integral_of_isLocalization R⁰ x
  change IsIntegral R (a.val • x) at m
  rw [Algebra.smul_def] at m
  exact ⟨a,nonZeroDivisors.ne_zero a.property,⟨_,m⟩,rfl⟩

theorem nonzero_multiple {s : LiftRing R} (hs : s ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∃ a : LiftRing R, s*a = algebraMap R _ b := by
  obtain ⟨b,m,a,ha⟩ := clear_field (s.val)⁻¹
  refine ⟨b,m,a,Subtype.ext ?_⟩
  have nz : s.val ≠ 0 := fun e => hs (Subtype.ext e)
  change s.val*a.val = algebraMap R L₀ b
  rw [ha,mul_left_comm,mul_inv_cancel₀ nz,mul_one]

theorem detect (closed : IsClosed (H : Set (Deck R))) (outside : g ∉ H) :
    ∃ s : LiftRing R, Fixed H s ∧ g • s ≠ s := by
  by_contra! h
  apply outside
  let N : ClosedSubgroup (Deck R) := ⟨H,closed⟩
  change g ∈ N.toSubgroup
  rw [← InfiniteGalois.fixingSubgroup_fixedField N,IntermediateField.mem_fixingSubgroup_iff]
  intro x m
  obtain ⟨b,hb,s,hs⟩ := clear_field x
  have base (u : Deck R) : u (algebraMap R L₀ b) = algebraMap R L₀ b :=
    congrArg Subtype.val (deck_base u b)
  have f : Fixed H s := by
    intro u hu
    apply Subtype.ext
    change u s.val = s.val
    rw [hs,map_mul,base,(IntermediateField.mem_fixedField_iff _ _).mp m u hu]
  have eq : g s.val = s.val := congrArg Subtype.val (h s f)
  rw [hs,map_mul,base] at eq
  have nz : algebraMap R L₀ b ≠ 0 := fun e =>
    hb ((map_eq_zero_iff _ (lift_injective R)).mp (Subtype.ext e))
  exact mul_left_cancel₀ nz eq

theorem Fixed.conj [H.Normal] {s : LiftRing R} (hs : Fixed H s) (g : Deck R) :
    Fixed H (g • s) := by
  intro u hu
  have h := congrArg (g • ·) (hs _ (Subgroup.Normal.conj_mem' inferInstance u hu g))
  rwa [← mul_smul,← mul_assoc,mul_inv_cancel_left,mul_smul] at h

theorem Fixed.multiple {s : LiftRing R} (hs : Fixed H s) (nz : s ≠ 0) :
    ∃ b : R, b ≠ 0 ∧ ∃ a : LiftRing R, Fixed H a ∧ s*a = algebraMap R _ b := by
  obtain ⟨b,m,a,e⟩ := nonzero_multiple nz
  refine ⟨b,m,a,fun g hg => mul_left_cancel₀ nz ?_,e⟩
  have r := congrArg (g • ·) e
  rwa [smul_mul',hs g hg,deck_base,← e] at r

variable [IsIntegrallyClosed R]

theorem inertia_witness {D : R} (h : g ∈ (NormalExtension.generic R).inertia D) :
    ∃ (F : Type) (_ : Field F) (y : LiftRing R →+* F),
      y (algebraMap R _ D) ≠ 0 ∧ ∀ s, y (g • s) = y s := h

/-- A finite quotient of the generic group is unramified on some
nonempty principal open. -/
theorem shrink (N : OpenNormalSubgroup (Deck R)) :
    ∃ b : R, b ≠ 0 ∧ (NormalExtension.generic R).inertia b ⊆ (N : Set (Deck R)) := by
  let Q := Deck R ⧸ N.toSubgroup
  let π : Deck R →* Q := QuotientGroup.mk' _
  have single (a : Q) :
      ∃ b : R, b ≠ 0 ∧ ∀ g : Deck R, π g = a → g ∈ (NormalExtension.generic R).inertia b → g ∈ N := by
    obtain ⟨g,rfl⟩ := (show Surjective π from QuotientGroup.mk'_surjective _) a
    by_cases m : g ∈ N
    · refine ⟨1,one_ne_zero,fun h e _ => ?_⟩
      exact (QuotientGroup.eq_one_iff _).mp (e.trans ((QuotientGroup.eq_one_iff _).mpr m))
    obtain ⟨s,f,n⟩ := detect (H := N.toSubgroup) N.isClosed m
    obtain ⟨b,nz,t,k⟩ := nonzero_multiple (sub_ne_zero.mpr n)
    refine ⟨b,nz,fun h e u => ?_⟩
    obtain ⟨L,_,y,z,r⟩ := inertia_witness (g := h) u
    have he : g • s = h • s := by
      rw [← inv_smul_eq_iff,← mul_smul]
      exact f _ (QuotientGroup.eq.mp e)
    exact (z (by rw [← k,map_mul,map_sub,he,r,sub_self,zero_mul])).elim
  choose b nz hb using single
  let := Fintype.ofFinite Q
  refine ⟨∏ a, b a,Finset.prod_ne_zero_iff.mpr fun a _ => nz a,fun g m => ?_⟩
  obtain ⟨L,_,y,x,r⟩ := inertia_witness m
  refine hb (π g) _ rfl ⟨L,inferInstance,y,?_,r⟩
  rw [map_prod,map_prod] at x
  exact Finset.prod_ne_zero_iff.mp x _ (Finset.mem_univ _)

end CatLib.Frobenius.External.Companion.Affine.Jets
