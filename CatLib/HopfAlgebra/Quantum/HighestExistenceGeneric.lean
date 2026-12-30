/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:18:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.WeightsSimple
public import CatLib.HopfAlgebra.Quantum.DividedPower

/-! # Bounds on generic highest-weight coefficients

The vacuum coefficient on a Verma module vanishes on the kernel of the
simple quotient. For a dominant integral weight in finite type, the simple
quotient has finitely many weights. As the Cartan matrix is nonsingular,
these weights bound the total degree of a nonvanishing lowering monomial.
-/

@[expose] public section

noncomputable section
namespace CatLib.QuantumGroup.Lusztig

open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k ι : Type*} [Field k] (D : Datum k ι) (a : ι → ℕ)
local notation "G" => generic D
local notation "L" => Datum.rootLattice G
local notation "hwgt" => (fun i => (a i : ℤ))
local notation "wt" => CartanDatum.weight (Datum.toCartanDatum G) hwgt
local notation "V" => SimpleModule L wt
local notation "z" => simpleVac L wt
local notation "vac" => vermaVac L wt
local notation "coeff" => vacFun L wt
local notation "act" => LatticeDatum.ofRoot L

/-- Any annihilator of the simple highest vector is in the right radical
of the vacuum pairing on the Verma module. -/
theorem generic_vac_of_annihilator {r : U G} (hr : act r • z = 0) (u : integral D) :
    coeff (act (u.val * r) • vac) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [← VermaModule.lowerSpan_eq_ker_vacFun]
  apply VermaModule.mem_lowerSpan_of_mem_maximalSubmodule
  rw [← SimpleModule.mk_eq_zero_iff, map_smul, SimpleModule.mk_vermaVac,
    map_mul act, mul_smul, hr, smul_zero]

/-- The rank-one integrability bound, valid without the finite type hypothesis. -/
theorem generic_vac_excess (i : ι) (n : ℕ) (h : a i < n) (u : integral D) :
    coeff (act (u.val * divided D .neg i n) • vac) = 0 := by
  refine generic_vac_of_annihilator D a ?_ u
  have hv : (L).lowering i ^ (a i + 1) • z = 0 :=
    F_pow_smul_simpleVac (LatticeDatum.weight_rootLattice_root G hwgt i)
  rw [divided, root, map_smul act, map_pow act, smul_assoc]
  change _ • ((L).lowering i ^ n • z) = 0
  rw [show n = n - (a i + 1) + (a i + 1) by omega, pow_add, mul_smul, hv,
    smul_zero, smul_zero]

private theorem ordinary_long [Fintype ι] (hc : D.toCartanDatum.IsFiniteType) :
    ∃ N : ℕ, ∀ w : List ι, N < w.length → (w.map (L).lowering).prod • z = 0 := by
  have hC : (G).IsFiniteType := hc
  have hq : ∀ n : ℕ, n ≠ 0 → (G).q ^ n ≠ 1 := by
    intro n hn e
    apply v_pow_ne_one (Nat.pos_of_ne_zero hn)
    rw [← Units.val_pow_eq_pow_val]
    exact congrArg Units.val e
  have hfd := finiteDimensional_simpleModule (P := G) hC hq (x := hwgt)
    (fun i => Int.natCast_nonneg _)
  have hfin : {χ : (ι →₀ ℤ) →+ ℤ | weightSpace L V χ ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace hq)
  have inj := CartanDatum.IsFiniteType.weight_sub_toWeight_count_injective (P := G) hC hwgt
  obtain ⟨N,hN⟩ := ((hfin.preimage inj.injOn).image Multiset.card).bddAbove
  refine ⟨N,fun w hw => ?_⟩
  by_contra nz
  apply hw.not_ge
  change (w : Multiset ι).card ≤ N
  apply hN
  refine ⟨(w : Multiset ι),?_,rfl⟩
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro hbot
  have mem := LatticeDatum.prod_F_smul_mem_weightSpace_weight (P := G)
    (y := hwgt) (v := z) (K_smul_simpleVac L wt) w
  rw [hbot] at mem
  exact nz mem

private theorem expand_lower (w : List (ι × ℕ)) :
    ∃ (l : List ι) (c : Frac), l.length = (w.map Prod.snd).sum ∧
      act (w.map (fun p => divided D .neg p.1 p.2)).prod • z =
        c • ((l.map (L).lowering).prod • z) := by
  induction w with
  | nil => exact ⟨[],1,by simp⟩
  | cons p w ih =>
    obtain ⟨l,c,h,e⟩ := ih
    refine ⟨List.replicate p.2 p.1 ++ l, (quantumFactorial ((G).param p.1) p.2)⁻¹ * c,
      by simp [h], ?_⟩
    rw [List.map_cons, List.prod_cons, map_mul act, mul_smul, e, divided, root, map_smul act,
      map_pow act, smul_assoc, smul_comm (_ ^ _), smul_smul, List.map_append, List.prod_append,
      List.map_replicate, List.prod_replicate, mul_smul (_ ^ _)]

/-- Uniform vanishing for all left translates of sufficiently long lowering words. -/
theorem generic_vac_long [Fintype ι] (hc : D.toCartanDatum.IsFiniteType) :
    ∃ N : ℕ, ∀ w : List (ι × ℕ), N < (w.map Prod.snd).sum → ∀ u : integral D,
      coeff (act (u.val * (w.map (fun p => divided D .neg p.1 p.2)).prod) • vac) = 0 := by
  obtain ⟨N,hN⟩ := ordinary_long D a hc
  refine ⟨N,fun w hw u => ?_⟩
  obtain ⟨l,c,h,e⟩ := expand_lower D a w
  refine generic_vac_of_annihilator D a ?_ u
  rw [e, hN l (by omega), smul_zero]

end CatLib.QuantumGroup.Lusztig
