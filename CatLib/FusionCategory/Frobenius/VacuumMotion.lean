/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:13:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.GoldenSafety
public import CatLib.FusionCategory.Frobenius.VacuumRestriction

/-! # A small vacuum moves a unit actor on every orbit of its stage -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


open Residue
local notation "Zbar" => integralClosure ℤ ℂ
local notation "D" => categoricalDimOfIso ℂ
variable {V : Set (SimpleClass C)} {l : ℕ} {b : ℂ} {H : IntermediateField ℚ ℂ}
open scoped IntermediateField
open InducedUnit CharacterProjector SelfDualSphericalization
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
local notation "F" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "e₀" => fusionUnitClass (C := C) ℂ

open Perron
variable {σ : ℂ ≃ₐ[ℚ] ℂ}

theorem golden_fixed (eq : f a ^ 2 = f a + 1) (fix : σ (d a) = d a) :
    σ (f a : ℂ) = (f a : ℂ) := by
  obtain ⟨τ,h⟩ := small_actor_conjugate (a := a) (by nlinarith)
  have e : (f a : ℂ)^2 = (f a : ℂ) + 1 := by exact_mod_cast eq
  rw [Complex.ofReal_pow,e] at h
  have poly : (d a ^ 2 - 1)^2 = d a ^ 2 := by
    apply τ.injective
    rw [map_pow,map_sub,map_one,h,add_sub_cancel_right,e]
  have roots : ((f a : ℂ) - (d a ^ 2 - 1)) * ((f a : ℂ) + (d a ^ 2 - 1) - 1) = 0 := by
    linear_combination e - poly
  rcases mul_eq_zero.mp roots with g|g
  · rw [sub_eq_zero.mp g,map_sub,map_one,map_pow,fix]
  have rel : (f a : ℂ) = 1 - (d a ^ 2 - 1) := by linear_combination g
  rw [rel,map_sub,map_sub,map_one,map_pow,fix]

theorem small_moves_unit (p : PivotalStructure C) (hs : p.IsSpherical) (mv : σ (F) ≠ (F))
    (small : ‖(F) / σ (F)‖ ≤ 31/10) (n : ℕ) :
    ∃ a ∈ T n, σ (d a) ≠ d a ∧ f a ^ 2 = f a + 1 ∧ ∀ x : I, a ∈ unitActors n x := by
  obtain ⟨u,vac,_⟩ := stage_vacuum p hs (simpleDoubleDualIso ℂ) n σ
  have ev := vac.fp_ratio
  have mv' := fp_ratio_moves mv
  rw [← ev,fusionFPDim_sum_simples,Complex.ofReal_sum] at mv'
  by_contra no
  apply mv'
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [Complex.ofReal_mul,Complex.ofReal_natCast,map_mul,map_natCast]
  by_cases zero : localRow (stageCat C n) u i = 0
  · change (localRow (stageCat C n) u i : ℂ) * _ = (localRow (stageCat C n) u i : ℂ) * _
    rw [zero,Nat.cast_zero,zero_mul,zero_mul]
  by_cases un : (e₀) = i
  · subst i
    rw [fusionFPDim_iso ℂ (fusionUnitClassRepIso ℂ),fusionFPDim_unit,Complex.ofReal_one,map_one]
  have eq := vac.golden mv small zero un
  have nz : 0 < Module.finrank ℂ (i.rep ⟶ (stageCat C n).property.ι.obj u.rep.1) :=
    Nat.pos_of_ne_zero zero
  have hom : ∃ f : i.rep ⟶ (stageCat C n).property.ι.obj u.rep.1, f ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero.mp nz
  have hi : i ∈ T n := by rw [← stageCat_mem]; exact u.rep.1.property i hom
  have fix : σ (d i) = d i := by_contra fun move =>
    no ⟨i,hi,move,eq,fun _ => ⟨hi,golden_safe eq _⟩⟩
  exact congrArg (_ * ·) (golden_fixed eq fix)

theorem gap_over_units (p : PivotalStructure C) (hs : p.IsSpherical)
    (mv : ¬ K (n+1) ≤ fixedBy σ) (fix : dimField (unitActors (n+1) x) ≤ fixedBy σ) :
    31/10 < ‖(F) / σ (F)‖ := by
  have other : σ (F) ≠ (F) := by
    intro h
    apply mv
    rw [field_eq_global p hs n]
    exact adjoin_simple_le_iff.mpr h
  by_contra! small
  obtain ⟨a,_,move,_,mem⟩ := small_moves_unit p hs other small (n+1)
  exact move (fix ((field_mem (units_closed _ _)).mpr (member (mem x))))

end CatLib.Frobenius.Tower.OrbitDegree
