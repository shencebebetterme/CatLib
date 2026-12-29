/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:20:33 +08:00
-/
module

public import CatLib.Classification.RankFive.DyadicCover
public import CatLib.Classification.RankFive.OrdinaryDescent
public import CatLib.FusionRing.GaloisRows

/-!
# Transitive rows and the quintic sphericality case

Both the ordinary and signed rows are Galois conjugates of the
corresponding dimension character. Their values are algebraic units,
since their squares run over ratios of conjugate weights. Thus the
two-primary comparison pairs the global FP dimension with a conjugate
of the intrinsic dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CatLib.IntrinsicSphericalization
open CategoryTheory MonoidalCategory FusionCenter BalancedCover
open scoped Classical CatLib.BalancedCover.Cover
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
attribute [local instance] FusionCategory.center Frobenius.coverBraiding
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => Cover C
local notation "I" => SimpleClass C
open GrothendieckRing InducedUnit FusionCenter.Restriction CharacterProjector
open scoped ComplexConjugate
local notation "P" => coverPivotal C
local notation "F" => fusionGlobalFPDim (C := C) ℂ

open IntermediateField
open scoped IntermediateField
local notation "G" => (ℂ ≃ₐ[ℚ] ℂ)
local notation "o" => (fusionUnitClass (C := C) ℂ)
attribute [local instance] dimensionField_finite dimensionField_isAbelianGalois

variable (nd : IsMugerNondegenerate C) [Fintype (SimpleClass (Cover C))]
    (γ : G) (maximum : ∀ σ : G, (σ (signedGlobal C)).re ≤ (γ (signedGlobal C)).re)
    [Subsingleton (Skeleton C)ˣ]

local notation "m" => braidedProfile nd γ maximum
variable (sep : SeparatedMasses C) (e : Fin 5 ≃ SimpleClass C) (e0 : e 0 = fusionUnitClass ℂ)

variable (T : PerronRows C)
    (deg : Module.finrank ℚ (dimensionField C) = 5)

include T deg in
private theorem quintic_order (σ : G) :
    (m).renumber e σ ^ 5 = 1 := by
  rw [← map_pow]
  apply Equiv.ext
  intro i
  apply e.injective
  rw [MassProfile.renumber_apply,Equiv.Perm.one_apply]
  have a := aut_pow_finrank _ (perronMass_mem nd (e i)) σ
  change (σ ^ Module.finrank ℚ (dimensionField C)) (perronMass C (e i) : ℂ) =
    (perronMass C (e i) : ℂ) at a
  rw [deg,perronMass_action nd,Complex.ofReal_inj] at a
  exact T.injective a


include deg maximum e in
theorem quintic_full (i : I) : ∃ σ, signedPerm nd σ o = i := by
  have eq : (m).orbit = Finset.univ := Finset.eq_univ_of_card _
    (by rw [(m).card_orbit,Fintype.card_congr e.symm,Fintype.card_fin]; exact deg)
  exact (m).in_orbit.mp (by rw [eq]; exact Finset.mem_univ _)

include T deg maximum e0 in
private theorem dyadic_rows
    (w : SimpleClass C → ℂ) (A : SimpleClass C → SimpleClass C → ℂ)
    (M : SimpleClass C → SimpleClass C → SimpleClass C → ℤ)
    (nz : ∀ i, w i ≠ 0) (square : ∀ i, A o i ^ 2 = w i / w o)
    (weight : ∀ (σ : G) i, σ (w i) = w (signedPerm nd σ i))
    (action : ∀ (σ : G) i j, σ (A i j) = A (signedPerm nd σ i) j)
    (mem : ∀ i j, A i j ∈ dimensionField C) (integral : ∀ i j, IsIntegral ℤ (A i j))
    (one : ∀ i, A i o = 1)
    (orth : ∀ i k, i ≠ k → ∑ j, A i j * A k j = 0)
    (mul : ∀ i j k, A i j * A i k = ∑ l, (M j k l : ℂ) * A i l) :
    DyadicCharacterTable (dimensionField C) (Matrix.of fun i j => A (e i) (e j))
      (fun i j l => M (e i) (e j) (e l)) := by
  have u := transitive_row_units o (signedPerm nd) (quintic_full nd γ maximum e deg)
    w A nz square weight action integral
  refine ⟨fun i j => mem _ _,fun i j => integral _ _,fun i j => (u _ _).2,
    fun i j => (u _ _).1,?_,?_,?_,?_⟩
  · intro i
    rw [Matrix.of_apply,e0,one]
  · intro i k ne
    exact (e.sum_comp (fun j => A (e i) j * A (e k) j)).trans
      (orth _ _ (e.injective.ne ne))
  · intro i j k
    exact (mul (e i) (e j) (e k)).trans
      (e.sum_comp (fun l => (M (e j) (e k) l : ℂ) * A (e i) l)).symm
  · intro σ
    refine ⟨(m).renumber e σ,quintic_order nd γ maximum e T deg σ,fun i j => ?_⟩
    rw [Matrix.of_apply,Matrix.of_apply,MassProfile.renumber_apply]
    exact action σ _ _


include nd maximum e0 T deg in
private theorem ordinary_units :
    DyadicCharacterTable (dimensionField C) (Matrix.of fun i j => T.row (e i) (e j))
      (fun i j l => (categoryTable ℂ e i j l : ℤ)) := by
  refine dyadic_rows nd γ maximum e e0 T deg
    (fun i => (perronMass C i : ℂ)) T.row
    (fun j k l => (fusionMultiplicity ℂ j.rep k.rep l.rep : ℤ))
    (fun i => Complex.ofReal_ne_zero.mpr (perronMass_pos _).ne') ?_
    (perronMass_action nd) (T.row_action nd) (T.row_mem nd) T.row_integral T.row_unit
    (fun _ _ ne => T.row_orth ne) ?_

  · intro i
    rw [T.row_vacuum,← Complex.ofReal_div,perronMass_quotient,Complex.ofReal_pow]
  · intro i j k
    simpa only [Int.cast_natCast] using T.row_mul i j k


include nd maximum e0 T deg in
private theorem signed_units :
    DyadicCharacterTable (dimensionField C) (Matrix.of fun i j => signedRow nd (e i) (e j))
      (fun i j l => signedCoefficient C (e i) (e j) (e l)) := by
  refine dyadic_rows nd γ maximum e e0 T deg
    (signedMass C) (signedRow nd) (signedCoefficient C)
    signedMass_ne ?_ (signedMass_action nd) (signedRow_action nd)
    (signedRow_mem nd T.separated) (signedRow_integral nd) (signedRow_unit nd)
    (fun _ _ ne => signedRow_pair_zero nd T.separated ne) (signedRow_mul nd)
  intro i
  rw [signedRow_vacuum,signedMass_vacuum,signedMass,div_inv_eq_mul,div_mul_cancel₀ _
    signedGlobal_ne]


include nd maximum e0 T deg in
/-- The global FP dimension equals a conjugate of the intrinsic dimension
in the transitive case. -/
theorem quintic_conjugate :
    ∃ σ : G, σ (signedGlobal C) = ((F) : ℂ) := by
  obtain ⟨p,h⟩ := cover_codegrees_match (dimensionField C) e e0
    (ordinary_units nd γ maximum e e0 T deg) (signed_units nd γ maximum e e0 T deg)
    (fun i => (perronMass C (e i) : ℂ)⁻¹) (fun i => (signedMass C (e i))⁻¹)
    (fun i => ((e.sum_comp (fun j => T.row (e i) j ^ 2)).trans (T.row_square _)).symm)
    (fun i => ((e.sum_comp (fun j => signedRow nd (e i) j ^ 2)).trans
      (signedRow_sq_sum nd T.separated _)).symm)
  obtain ⟨σ,hσ⟩ := quintic_full nd γ maximum e deg (e (p.symm 0))
  refine ⟨σ,?_⟩
  have a := h (p.symm 0)
  rw [p.apply_symm_apply,e0,perronMass_vacuum,Complex.ofReal_inv,inv_inv,
    ← hσ,← signedMass_action nd,signedMass_vacuum,map_inv₀,inv_inv] at a
  exact a.symm

end CatLib.RankFive
