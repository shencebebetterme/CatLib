module

public import CatLib.Modular.WZW.TypeCKernel
public import CatLib.Modular.WZW.TypeCOrbit

/-! # Exterior polynomials as signed subset sums

Each coefficient is the sum of monomials indexed by subsets of the
signed vector letters. The Weyl group permutes these subsets.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeC
open Polynomial Finset LieTheory.Affine AlternatingFourier
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
local notation "T" => DynkinType.C n hn
local notation "J" => Bool × Fin n

/-- Weight of a subset of the signed letters. Opposite letters cancel. -/
def subsetWeight (s : Finset (J)) : (T).levelForm.lattice :=
  ∑ j ∈ s, (T).dynkinCoordinates.symm (step j)

theorem subsetWeight_coords (s : Finset (J)) :
    (T).dynkinCoordinates (subsetWeight hn s) = ∑ j ∈ s, step j := by
  induction s using Finset.induction_on with
  | empty =>
    rw [subsetWeight,sum_empty,sum_empty]
    exact add_left_cancel (show (T).dynkinCoordinates 0 + (T).dynkinCoordinates 0 =
      (T).dynkinCoordinates 0 + 0 by rw [← (T).coordinates_add,add_zero,add_zero])
  | @insert i s hi ih =>
    rw [subsetWeight, sum_insert hi, sum_insert hi, (T).coordinates_add, Equiv.apply_symm_apply]
    exact congrArg (step i + ·) ih

theorem subsetWeight_orbit (w : (T).WeylGroup) :
    ∃ e : Equiv.Perm (J), ∀ s : Finset (J),
      (T).onLattice w (subsetWeight hn s) = subsetWeight hn (s.map e.toEmbedding) := by
  obtain ⟨e,he⟩ := step_permutation hn w
  refine ⟨e, fun s => ?_⟩
  rw [subsetWeight,subsetWeight,sum_map]
  simp_rw [Equiv.toEmbedding_apply, ← he]
  apply Subtype.ext
  simp only [DynkinType.onLattice, Submodule.coe_sum, map_sum]

private theorem signedPhase (b : Fin n → ℕ) (j : Fin n) :
    (T).probePhase k b ((T).dynkinCoordinates.symm (step (false,j))) =
      (letter hn k b j)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  let x := (T).dynkinCoordinates.symm (eps j)
  let y := (T).dynkinCoordinates.symm (step (false,j))
  have e : y + x = 0 := by
    apply (T).dynkinCoordinates.injective
    have h := subsetWeight_coords hn ∅
    simp [subsetWeight] at h
    rw [(T).coordinates_add, Equiv.apply_symm_apply, Equiv.apply_symm_apply,h]
    simp [step]
  change (T).probePhase k b y * (T).probePhase k b x = 1
  rw [DynkinType.probePhase, DynkinType.probePhase, ← map_mul, ← ofAdd_add, e, ofAdd_zero, map_one]

theorem elementary_eq (b : Fin n → ℕ) (r : ℕ) :
    elementary hn k b r = ∑ s ∈ powersetCard r (univ : Finset (J)),
      (T).probePhase k b (subsetWeight hn s) := by
  let f := fun j : J => (T).probePhase k b ((T).dynkinCoordinates.symm (step j))
  have ep : poly hn k b = ∏ j : J, (1 + C (f j) * X) := by
    rw [poly, Fintype.prod_prod_type_right]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.prod_bool, quadratic, show f (false,i) = _ from signedPhase hn k b i,
      mul_comm _ X,mul_comm _ X]
    rfl
  rw [elementary, ep, prod_one_add, finsetSum_coeff, powersetCard_eq_filter, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  rw [prod_mul_distrib, prod_const, ← map_prod, coeff_C_mul_X_pow]
  refine if_congr eq_comm ?_ rfl
  unfold f DynkinType.probePhase subsetWeight
  rw [← map_prod, ← ofAdd_sum]

theorem elementary_weyl (b : Fin n → ℕ) (r : ℕ) (w : (T).WeylGroup) :
    ∑ s ∈ powersetCard r (univ : Finset (J)),
      (T).probePhase k b ((T).onLattice w (subsetWeight hn s)) = elementary hn k b r := by
  obtain ⟨e,he⟩ := subsetWeight_orbit hn w
  have hm := powersetCard_map e.toEmbedding r univ
  rw [map_univ_equiv] at hm
  rw [elementary_eq]
  conv_rhs => rw [hm, sum_map]
  simp_rw [he]
  rfl

end CatLib.WZW.TypeC
