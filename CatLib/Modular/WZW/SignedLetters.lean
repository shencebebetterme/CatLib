/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:36:48 +08:00
-/
module

public import CatLib.Modular.WZW.VectorKernel
public import CatLib.Modular.WZW.CharacterOrbitSpan

/-! # Exterior polynomials as signed subset sums

Each coefficient is the sum of monomials indexed by subsets of the
signed vector letters. The Weyl group permutes these subsets.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open Polynomial Finset LieTheory.Affine AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- A Weyl-stable list of pairs of opposite integral weights. -/
structure SignedLetters (t : DynkinType) (n : ℕ) where
  step : Bool × Fin n → Fin t.rank → ℤ
  neg : ∀ j, step (false,j) = -step (true,j)
  perm : ∀ w : t.WeylGroup, ∃ e : Equiv.Perm (Bool × Fin n), ∀ j,
    t.onLattice w (t.dynkinCoordinates.symm (step j)) = t.dynkinCoordinates.symm (step (e j))

namespace SignedLetters
variable {n : ℕ} {t : DynkinType} (A : SignedLetters t n) (k : ℕ)
local notation "J" => Bool × Fin n

def letter (b : Fin t.rank → ℕ) (j : Fin n) : ℂ :=
  t.probePhase k b (t.dynkinCoordinates.symm (A.step (true,j)))

def elementary (b : Fin t.rank → ℕ) (r : ℕ) : ℂ :=
  (∏ j, VectorKernel.quadratic (A.letter k b j)).coeff r

/-- Weight of a subset of the signed letters. Opposite letters cancel. -/
def subsetWeight (s : Finset (J)) : t.levelForm.lattice :=
  ∑ j ∈ s, t.dynkinCoordinates.symm (A.step j)

theorem subsetWeight_coords (s : Finset (J)) :
    t.dynkinCoordinates (subsetWeight A s) = ∑ j ∈ s, A.step j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [subsetWeight,sum_empty,sum_empty]
    exact add_left_cancel (show t.dynkinCoordinates 0 + t.dynkinCoordinates 0 =
      t.dynkinCoordinates 0 + 0 by rw [← t.coordinates_add,add_zero,add_zero])
  | @insert i s hi ih =>
    rw [subsetWeight, sum_insert hi, sum_insert hi, t.coordinates_add, Equiv.apply_symm_apply]
    exact congrArg (A.step i + ·) ih

theorem subsetWeight_orbit (w : t.WeylGroup) :
    ∃ e : Equiv.Perm (J), ∀ s : Finset (J),
      t.onLattice w (subsetWeight A s) = subsetWeight A (s.map e.toEmbedding) := by
  obtain ⟨e,he⟩ := A.perm w
  refine ⟨e, fun s => ?_⟩
  rw [subsetWeight,subsetWeight,sum_map]
  simp_rw [Equiv.toEmbedding_apply, ← he]
  apply Subtype.ext
  simp only [DynkinType.onLattice, Submodule.coe_sum, map_sum]

private theorem signedPhase (b : Fin t.rank → ℕ) (j : Fin n) :
    t.probePhase k b (t.dynkinCoordinates.symm (A.step (false,j))) =
      (letter A k b j)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  let x := t.dynkinCoordinates.symm (A.step (true,j))
  let y := t.dynkinCoordinates.symm (A.step (false,j))
  have e : y + x = 0 := by
    apply t.dynkinCoordinates.injective
    have h := subsetWeight_coords A ∅
    simp [subsetWeight] at h
    rw [t.coordinates_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,h]
    simp [A.neg]
  change t.probePhase k b y * t.probePhase k b x = 1
  rw [DynkinType.probePhase, DynkinType.probePhase, ← map_mul, ← ofAdd_add, e, ofAdd_zero, map_one]

theorem elementary_eq (b : Fin t.rank → ℕ) (r : ℕ) :
    elementary A k b r = ∑ s ∈ powersetCard r (univ : Finset (J)),
      t.probePhase k b (subsetWeight A s) := by
  let f := fun j : J => t.probePhase k b (t.dynkinCoordinates.symm (A.step j))
  have ep : (∏ j, VectorKernel.quadratic (A.letter k b j)) = ∏ j : J, (1 + C (f j) * X) := by
    rw [Fintype.prod_prod_type_right]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool, VectorKernel.quadratic, show f (false,i) = _ from signedPhase A k b i,
      mul_comm _ X,mul_comm _ X]
    rfl
  rw [elementary, ep, prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  refine if_congr eq_comm ?_ rfl
  unfold f DynkinType.probePhase subsetWeight
  rw [← map_prod, ← ofAdd_sum]

theorem elementary_weyl (b : Fin t.rank → ℕ) (r : ℕ) (w : t.WeylGroup) :
    ∑ s ∈ powersetCard r (univ : Finset (J)),
      t.probePhase k b (t.onLattice w (subsetWeight A s)) = elementary A k b r := by
  obtain ⟨e,he⟩ := subsetWeight_orbit A w
  have hm := powersetCard_map e.toEmbedding r univ
  rw [map_univ_equiv] at hm
  rw [elementary_eq]
  conv_rhs => rw [hm, sum_map]
  simp_rw [he]
  rfl

theorem elementary_mem (S : Submodule ℂ ((Fin t.rank → ℕ) → ℂ)) (r : ℕ)
    (h : ∀ s : Finset (J), s.card = r → t.orbitProbe k (A.subsetWeight s) ∈ S) :
    (fun b => A.elementary k b r) ∈ S := by
  have hc : (Fintype.card t.WeylGroup : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  apply (S.smul_mem_iff hc).mp
  have he : (Fintype.card t.WeylGroup : ℂ) • (fun b => A.elementary k b r) =
      ∑ s ∈ powersetCard r (univ : Finset (J)), t.orbitProbe k (A.subsetWeight s) := by
    funext b
    simp only [Pi.smul_apply, Finset.sum_apply, DynkinType.orbitProbe]
    rw [sum_comm]
    simp_rw [elementary_weyl]
    rw [sum_const,card_univ,Nat.cast_smul_eq_nsmul]
  rw [he]
  exact S.sum_mem fun s hs => h s (mem_powersetCard.mp hs).2

end SignedLetters
end CatLib.WZW
