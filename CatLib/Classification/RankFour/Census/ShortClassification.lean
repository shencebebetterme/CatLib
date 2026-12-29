/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:20:40 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Checked
public import CatLib.Classification.RankFour.Census.PerronBound
public import CatLib.Classification.RankFour.Census.Relabeling
public import CatLib.Classification.RankFour.Census.RowCoverage
public import CatLib.Classification.RankFour.DimensionCutoff
public import CatLib.Classification.RankFour.PseudoUnitaryBound
public import CatLib.Classification.RankFour.SmallGenerator
public import CatLib.FusionRing.Table.CoefficientBound

/-! # The short list for a rank-four category with a Perron conjugate

Choose a smallest nonunit as the first generator. Apply the Casimir and
moment bounds to its square and to the remaining entries of its fusion
matrix. The resulting integer problem has a kernel-checked finite solution.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.Census
open CategoryTheory MonoidalCategory SelfDualSphericalization FusionCenter
attribute [local instance] centerRigid
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

private theorem number_smallest (rank : Fintype.card (SimpleClass C) = 4) :
    ∃ f : Fin 4 ≃ SimpleClass C, f 0 = fusionUnitClass ℂ ∧
      (categoryTable ℂ f).fpDim 1 ≤ (categoryTable ℂ f).fpDim 2 ∧
      (categoryTable ℂ f).fpDim 1 ≤ (categoryTable ℂ f).fpDim 3 ∧
      categoryTable ℂ f 1 1 2 ≤ categoryTable ℂ f 1 1 3 := by
  obtain ⟨e,un,_⟩ := category_number_duality ℂ rank
  obtain ⟨π,p₀,yz,zx⟩ := order_nonunit_three (fun i => fusionFPDim ℂ (e i).rep)
  let f := ((Equiv.swap 1 2).trans π).trans e
  have unit : f 0 = fusionUnitClass ℂ := by
    change e (π 0) = _
    rw [p₀,un]
  rcases le_total (categoryTable ℂ f 1 1 2) (categoryTable ℂ f 1 1 3) with h|h
  · refine ⟨f,unit,?_,?_,h⟩ <;> rw [categoryTable_fpDim,categoryTable_fpDim]
    · exact yz.trans zx
    · exact yz
  · refine ⟨(Equiv.swap 2 3).trans f,unit,?_,?_,h⟩ <;>
      rw [categoryTable_fpDim,categoryTable_fpDim]
    · exact yz
    · exact yz.trans zx

private theorem square_sum {t : FusionTable 4} (h : t.Laws 0 id)
    (x : t.fpDim 1 < 13) (xy : t.fpDim 1 ≤ t.fpDim 2) (xz : t.fpDim 1 ≤ t.fpDim 3) :
    t 1 1 1 + t 1 1 2 + t 1 1 3 ≤ 12 := by
  have d := h.fpDim_dimensionCharacter
  have pos := d.positive 1
  have eq := d.map_mul 1 1
  rw [Fin.sum_univ_four] at eq
  have a := mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg (t 1 1 2))
  have b := mul_le_mul_of_nonneg_left xz (Nat.cast_nonneg (t 1 1 3))
  have bound : (t 1 1 1:ℝ) + t 1 1 2 + t 1 1 3 < 13 := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [eq,a,b,mul_lt_mul_of_pos_right x pos,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (t 1 1 0)) (d.positive 0).le]
  have : t 1 1 1 + t 1 1 2 + t 1 1 3 < 13 := by exact_mod_cast bound
  omega

/-- An embedding at which the global dimension attains its Perron
value reduces the noninvertible case to eleven explicit tables. -/
theorem short_candidates_of_global (sd : SelfDualSimples C)
    (rank : Fintype.card (SimpleClass C) = 4)
    (noninv : ∀ i : SimpleClass C, i ≠ fusionUnitClass ℂ → ¬ IsTensorInvertible i.rep)
    (p : PivotalStructure C) (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (hp : σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) =
      (fusionGlobalFPDim (C:=C) ℂ : ℂ))
    (cut : fusionGlobalFPDim (C:=C) ℂ < 3600) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧
      Parameters.read (ordinaryTensor e) ∈ shortCandidates := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨f,un,xy,xz,bc⟩ := number_smallest rank
  let t := categoryTable ℂ f
  let P := Parameters.read (ordinaryTensor f)
  have tab : P.tensor = ordinaryTensor f := read_ordinaryTensor sd f un
  have assoc : Associative P.tensor := tab ▸ ordinaryTensor_associative f
  have h : t.Laws 0 id := laws_of_selfDual sd f un
  obtain ⟨R,one,m₂,m₃⟩ := exists_perron_frame sd f un p hs σ
    (norm_galois_pivotalDimension_eq_of_global p hs σ hp)
  have deg : R.degree 0 = t.globalFPDim := by
    rw [Parameters.RealCharacterFrame.degree,R.first]
    rfl
  have small : t.globalFPDim < 3600 := by rw [categoryTable_globalFPDim]; exact cut
  obtain ⟨diag,tr⟩ := P.casimir_bounds h (fun i j k => by rw [tab];rfl)
  rw [P.trace_casimir,← deg] at tr
  rw [← deg] at diag
  obtain ⟨x,gram,test⟩ := R.small_generator assoc one xy xz
    (deg.trans_lt small) (diag 1) tr m₂ m₃
  have bound := h.coefficient_le_of_globalFPDim_lt 59 (by norm_num;exact small)
  have row (i j : Fin 4) : t 1 i j ≤ 12 := by
    have : t 1 i j < 13 := by exact_mod_cast (h.coefficient_le_fpDim 1 i j).trans_lt x
    omega
  change P.casimir 1 1 ≤ 177 at gram
  rw [P.casimir_one_one] at gram
  have eqs : P.equations := (selfDual_associative_iff ..).mp assoc
  have sq := category_admissibleSquares sd f un noninv
  have hit : covered P = true := by
    refine covered_of_bounds complete_true bc (square_sum h x xy xz)
      (row 2 2) (row 3 3) ?_ (Nat.lt_succ_of_le (bound 2 2 2))
      (Nat.lt_succ_of_le (bound 2 2 3)) (Nat.lt_succ_of_le (bound 2 3 3))
      (Nat.lt_succ_of_le (bound 3 3 3)) eqs sq
    dsimp only [P,Parameters.read,ordinaryTensor] at gram
    exact_mod_cast gram
  have perron := perronTest_of_global sd f un p hs σ hp
  change admissibleSquares P = true at sq
  change perronTest P = true at perron
  change P.traceTest = true at test
  simp only [covered,sq,decide_eq_true eqs,test,perron,Bool.true_and,Bool.not_true,
    Bool.false_or,List.any_eq_true,decide_eq_true_eq] at hit
  obtain ⟨q,hq,mem⟩ := hit
  obtain ⟨k,rfl⟩ := (mem_relabelings P q).mp hq
  refine ⟨(labelPerm k).trans f,by rw [Equiv.trans_apply,labelPerm_zero,un],?_⟩
  rw [← read_permuted_tensor,tab] at mem
  exact mem

end CatLib.RankFour.Census
