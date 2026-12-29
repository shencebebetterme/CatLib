/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:09:45 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedInduction
public import CatLib.FusionCategory.Sphericalization.OrdinaryQuotient
public import CatLib.FusionCategory.Codegree.CharacterRank

/-! # Induced-unit entries in the two quotients

The unit and its negative lift are disjoint in central restrictions.
Consequently the unit coefficient is one in both projections of an induced
line. Reciprocity gives the sum of any row over either sector of induction.
See S. Palcoux, hexagon 2611.00986v3, Lemma 6.1, pp. 9–10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter CharacterProjector InducedUnit
open BalancedCover CentralInvolution SphericalCharacter
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
attribute [local instance] fusionCategory_center FusionCategory.center
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 840000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "R" => (GrothendieckRing C →+* ℂ)

namespace SphericalCharacter

variable {p : PivotalStructure C} (hs : p.IsSpherical)
local notation "A" => centralClass p hs

/-- A rational row is constant on any Galois orbit of character columns. -/
theorem rational_entry (χ : R) (rational : ∀ σ : G, σ.toRingHom.comp χ = χ)
    (ψ : R) (σ : G) :
    χ (GrothendieckRing.of (A (σ.toRingHom.comp ψ)).rep.1) =
      χ (GrothendieckRing.of (A ψ).rep.1) := by
  have fixed (x : GrothendieckRing C) : σ (χ x) = χ x := DFunLike.congr_fun (rational σ) x
  have aut (ρ : R) : σ (dualCodegree ρ) = dualCodegree (σ.toRingHom.comp ρ) :=
    (dualCodegree_comp σ.toRingHom ρ).symm
  have eq := congrArg σ ((line p hs χ).reciprocity hs (line p hs ψ))
  rw [map_mul,map_mul,aut,aut,rational σ,fixed] at eq
  have nz : dualCodegree (σ.toRingHom.comp ψ) ≠ 0 := by
    intro z
    have h := dualCodegree_positive (σ.toRingHom.comp ψ)
    rw [z,Complex.zero_re] at h
    exact lt_irrefl _ h
  apply mul_right_cancel₀ nz
  rw [(line p hs χ).reciprocity hs (line p hs (σ.toRingHom.comp ψ))]
  exact eq.symm

/-- Reciprocity expresses a sector sum as a unit coefficient. -/
theorem sum_restrictions {T : Type*} [Ring T] [Fintype (T →+* ℂ)] (χ : R)
    (q : GrothendieckRing C →+* T) (f : (T →+* ℂ) → ℂ)
    (deg : ∀ ψ, dualCodegree (ψ.comp q) = 2 * f ψ)
    (one : ∑ ψ : T →+* ℂ, ψ (q (GrothendieckRing.of (A χ).rep.1)) / f ψ = 1) :
    ∑ ψ : T →+* ℂ, χ (GrothendieckRing.of (A (ψ.comp q)).rep.1) = dualCodegree χ / 2 := by
  have eq (ψ : T →+* ℂ) : χ (GrothendieckRing.of (A (ψ.comp q)).rep.1) =
      ψ (q (GrothendieckRing.of (A χ).rep.1)) / f ψ * (dualCodegree χ / 2) := by
    have pos := dualCodegree_positive (ψ.comp q)
    have nz : f ψ ≠ 0 := by intro z; simp [deg,z] at pos
    have h := (line p hs χ).reciprocity hs (line p hs (ψ.comp q))
    rw [deg,RingHom.comp_apply] at h
    field_simp
    linear_combination h
  rw [Finset.sum_congr rfl (fun i _ => eq i),← Finset.sum_mul,one,one_mul]

end SphericalCharacter
namespace IntrinsicSphericalization
open FusionCenter.Restriction
variable (C)
local notation "D" => Cover C
local notation "U" => (GrothendieckRing (D) →+* ℂ)
local notation "K" => (signedGrothendieckRing C →+* ℂ)
local notation "P" => coverPivotal C
local notation "S" => coverPivotal_spherical C
local notation "F" => forgetGrothendieckRing C
local notation "q" => quotientMap (signClass C + 1)
local notation "A" => centralClass (P) (S)
local notation "u" => (fusionUnitClass (C := C) ℂ)

/-- Ordinary rows as a subfamily of character lines on the cover. -/
def ordinaryRows : R ↪ U where
  toFun χ := χ.comp (F)
  inj' := by
    intro χ ψ e
    apply RingHom.ext
    intro x
    obtain ⟨y,rfl⟩ := forgetGrothendieckRing_surjective C x
    exact DFunLike.congr_fun e y

/-- Signed rows as a subfamily of character lines on the cover. -/
def negativeRows : K ↪ U := ⟨_,signed_pullback_injective C⟩

theorem ordinary_sign (χ : R) : ordinaryRows C χ (signClass C) = 1 := by
  change χ (forgetGrothendieckRing C (GrothendieckRing.of (signObject C))) = 1
  rw [forgetGrothendieckRing_of,show (signObject C).obj = 𝟙_ C from rfl,
    GrothendieckRing.of_unit,map_one]

theorem negative_sign (χ : K) : negativeRows C χ (signClass C) = -1 := by
  change χ (q (signClass C)) = -1
  rw [quotientMap_add_one,map_neg,map_one]

variable [Fintype (SimpleClass (Cover C))]

theorem signed_induction_sum [Fintype K]
    (full : Fintype.card K = Fintype.card (SimpleClass C)) (χ : U) :
    ∑ ψ : K, χ (GrothendieckRing.of (A (negativeRows C ψ)).rep.1) = dualCodegree χ / 2 := by
  apply sum_restrictions (S) χ (q) (signedQuotientCodegree C) (signedQuotientCodegree_pullback C)
  rw [signed_unit_column C full]
  change (((signedGrothendieckBasis C).repr (signedInduction C χ) u : ℤ) : ℂ) = 1
  rw [signedInduction_unit,Int.cast_one]

theorem ordinary_induction_sum [Fintype R]
    (full : Fintype.card R = Fintype.card (SimpleClass C)) (χ : U) :
    ∑ ψ : R, χ (GrothendieckRing.of (A (ordinaryRows C ψ)).rep.1) = dualCodegree χ / 2 := by
  apply sum_restrictions (S) χ (F) dualCodegree ordinaryCodegree_pullback
  let := SimpleClass.fintype ℂ (Center (D))
  let Z := (A) χ
  let l := simpleClasses C
  have pos := (positiveUnit_restrictionCoeff C Z).trans
    ((vacuum_induction Z).trans (line (P) (S) χ).one)
  have neg := unit_sign_restriction_disjoint C Z
  dsimp only at neg
  rw [pos,mul_one] at neg
  have col (b : Bool) (i : SimpleClass C) :
      F (GrothendieckRing.of (l (b,i)).rep) = GrothendieckRing.of i.rep := by
    rw [GrothendieckRing.of_iso (signedObjectIso C b i),forgetGrothendieckRing_of]
    cases b <;> rfl
  have unit (i : SimpleClass C) : ∑ ψ : R, ψ (GrothendieckRing.of i.rep) / dualCodegree ψ =
      if i = u then 1 else 0 :=
    CatLib.Codegree.full_unit_column (id : R → R) Function.injective_id full i
  rw [GrothendieckRing.of_eq_sum_simples ℂ,← l.sum_comp,Fintype.sum_prod_type]
  simp only [map_sum,zsmul_eq_mul,map_mul,map_natCast,Int.cast_natCast,col,
    Finset.sum_div,mul_div_assoc]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := R)) (t := Finset.univ (α := SimpleClass C))]
  simp_rw [
    ← Finset.mul_sum,unit]
  simp only [Fintype.sum_bool,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true]
  change (restrictionCoeff ℂ (Center.forget (D)) (l (true,u)) Z : ℂ) +
    restrictionCoeff ℂ (Center.forget (D)) (l (false,u)) Z = _
  rw [show l = simpleClasses C from rfl,neg,pos]
  norm_num

end IntrinsicSphericalization
end CatLib
