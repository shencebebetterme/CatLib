/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:31:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CharacterDegrees
public import CatLib.FusionCategory.Frobenius.IrrationalActor

/-! # A common positive conjugate from any stage of the adjoint tower

At each stage the categorical and Perron orbit masses have exactly
the same index in their respective global dimensions. A conjugate
matching the squares on the stage therefore matches them everywhere.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x : SimpleClass C}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "e₀" => fusionUnitClass (C := C) ℂ
local notation "f" => Perron.f

variable (C) in
def GlobalConjugacy : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ i : I, σ (d i ^ 2) = (f i : ℂ)^2

theorem lift_stage (σ : ℂ ≃+* ℂ)
    (e : ∀ a ∈ T n, σ (d a ^ 2) = (f a : ℂ)^2) (x : I) :
    σ (d x ^ 2) = (f x : ℂ)^2 := by
  let hu := (fusionBasedRingData_isFusion (C := C) ℂ).2
  have idx (y : I) : σ (∑ i : I, d i ^ 2) =
      (orbitIndex (B) y n : ℂ) * σ (mass d (piece C n y)) := by
    rw [index_mass hu (signed_weights C) y n,map_mul,map_natCast]
    rfl
  have fp (y : I) : ((∑ i : I, f i ^ 2 : ℝ) : ℂ) =
      (orbitIndex (B) y n : ℂ) * ((mass f (piece C n y) : ℝ) : ℂ) := by
    rw [index_mass hu Perron.fp_weights y n,Complex.ofReal_mul,Complex.ofReal_natCast]
    rfl
  have total : σ (∑ i : I, d i ^ 2) = ((∑ i : I, f i ^ 2 : ℝ) : ℂ) := by
    rw [idx (e₀),fp (e₀),unit_piece,
      Perron.mapped_mass (T n) σ 1 (fun a ha => by rw [one_mul,e a ha]),one_mul]
  have cl := closed_stage (B) n
  obtain ⟨c,scale⟩ := Perron.orbit_scale cl σ e x
  have eq : σ (∑ i : I, d i ^ 2) = c * ((∑ i : I, f i ^ 2 : ℝ) : ℂ) := by
    rw [idx x,fp x,Perron.mapped_mass (piece C n x) σ c scale,mul_left_comm]
  have nz : (∑ i : I, f i ^ 2 : ℝ) ≠ 0 :=
    (sum_pos (fun i _ => sq_pos_of_pos (Perron.pos i)) ⟨x,mem_univ _⟩).ne'
  rw [total] at eq
  have one : c = 1 := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr nz) (by rw [one_mul]; exact eq.symm)
  rw [scale x (self_mem (B) hu cl x),one,one_mul]

include hs in
theorem PositiveStage.global (e : PositiveStage p n) : GlobalConjugacy C := by
  obtain ⟨σ,eq⟩ := e
  refine ⟨σ,lift_stage (n := n) σ.toRingEquiv ?_⟩
  intro a ha
  change σ (d a ^ 2) = _
  rw [← pivotal_square p hs,map_pow,eq a ha]

def LargeOrbits (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] :=
  ∀ n (x : SimpleClass C), finrank ℚ (orbitSpan n x) + finrank ℚ (fpField C n) ≤
    (univ.filter (· ∈ piece C n x)).card

include hs in
theorem dichotomy : GlobalConjugacy C ∨ LargeOrbits C := by
  refine or_iff_not_imp_left.mpr fun no n x => character_bound p hs n x ?_
  exact fun e => no (e.global p hs)

include hs in
theorem global_of_short
    (short : (univ.filter (· ∈ piece C n x)).card <
      finrank ℚ (orbitSpan n x) + finrank ℚ (fpField C n)) : GlobalConjugacy C :=
  (positive_of_short p hs short).global p hs

theorem global_dimension (σ : ℂ ≃ₐ[ℚ] ℂ) (eq : ∀ i : I, σ (d i ^ 2) = (f i : ℂ)^2)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) :
    σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  rw [intrinsicDimension_eq_sum C s,map_sum,fusionGlobalFPDim_numbering ℂ (Equiv.refl I),
    Complex.ofReal_sum]
  exact sum_congr rfl fun i _ => (eq i).trans (Complex.ofReal_pow _ _).symm

theorem GlobalConjugacy.iff_fp (conj : GlobalConjugacy C)
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (x : I) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) ↔
      IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / f x) := by
  obtain ⟨σ,eq⟩ := conj
  have dim := global_dimension σ eq s
  have map : σ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) =
      (((fusionGlobalFPDim (C := C) ℂ / f x) ^ 2 : ℝ) : ℂ) := by
    rw [norm_eq C,map_div₀,map_pow,eq x,dim,Complex.ofReal_pow,Complex.ofReal_div,div_pow]
  constructor
  · intro h
    have hi : IsIntegral ℤ (σ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x))) :=
      h.map σ.toRingEquiv.toRingHom.toIntAlgHom
    rw [map] at hi
    exact IsIntegral.of_pow (by decide : 0 < 2)
      ((isIntegral_algebraMap_iff («B» := ℂ)).mp hi)
  intro h
  rw [← σ.symm_apply_apply (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)),map]
  exact ((h.pow 2).map Complex.ofRealHom.toIntAlgHom).map σ.symm.toRingEquiv.toRingHom.toIntAlgHom

include hs in
theorem iff_fp_of_short
    (short : (univ.filter (· ∈ piece C n x)).card <
      finrank ℚ (orbitSpan n x) + finrank ℚ (fpField C n))
    (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep) (y : I) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s y)) ↔
      IsIntegral ℤ (fusionGlobalFPDim (C := C) ℂ / f y) :=
  (global_of_short p hs short).iff_fp s y

end OrbitDegree
end CatLib.Frobenius.Tower
