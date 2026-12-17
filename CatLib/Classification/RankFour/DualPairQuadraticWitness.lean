/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:24:29 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairCoordinates
public import CatLib.Classification.RankFour.DualPairObstructionData

/-! # Quadratic arithmetic attached to a hypothetical unspherical dual-pair category -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter IntermediateField
open scoped Classical IntermediateField
namespace CatLib.RankFour

namespace DualPairCover
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i))

include u dual in
/-- An unspherical fusion category with a dual pair supplies every field,
positivity and signed divisibility condition in the quadratic obstruction. -/
theorem quadratic_witness (none : ¬AdmitsSphericalStructure C) : Nonempty DualPairQuadraticWitness := by
  obtain ⟨O,htO⟩ := exists_ordinary_form C x u dual
  obtain ⟨v,w,vp,wp,ordRow,Dval,_⟩ := ordinary_coordinates C x u dual O htO
  let o : O.RealRow := ⟨v,w,ordRow⟩
  obtain ⟨a,b,c,d,e,f,tab,eq⟩ := signed_normal_form C x u dual
  let S : PairForm := ⟨a,b,c,d,e,f,eq⟩
  have ts i j k : signedCoefficient C (x i) (x j) (x k) = S.table i j k :=
    congrFun (congrFun (congrFun tab i) j) k
  obtain ⟨sr,sv,sw⟩ := S.real_row (signed_coordinates C x u dual S ts)
  let s : S.RealRow := ⟨_,_,sr⟩
  change (s.v:ℂ) = dimension C (x 1) at sv
  change (s.w:ℂ) = dimension C (x 2) at sw
  let L := adjoin ℚ {dimension C (x 1),dimension C (x 2)}
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  obtain ⟨same,deg⟩ := dimensionField_eq_quadratic C x u dual none
  change L = ℚ⟮D⟯ at same
  change Module.finrank ℚ L=2 at deg
  have Dmem : D ∈ L := same ▸ mem_adjoin_simple_self ℚ D
  have irr : ¬ ∃ q : ℚ,(q:ℂ) = D := by
    rintro ⟨q,eq⟩
    have bot : ℚ⟮D⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (eq ▸ (⊥:IntermediateField ℚ ℂ).algebraMap_mem q)
    rw [same,bot,IntermediateField.finrank_bot] at deg
    contradiction
  obtain ⟨σ,move,tr⟩ := RankThree.quadratic_embedding_pair L deg Dmem irr
  have hD : (o.mass:ℂ)=D := congrArg ((↑):ℝ → ℂ) Dval.symm
  have E : (s.mass:ℂ)=∑ i, dimension C i^2 := by
    rw [← x.sum_comp]
    have row := dimension_row C x u dual
    change (s.mass:ℂ) = ∑ k : Fin 4, (fun i => dimension C (x i)) k^2
    rw [row]
    simp [PairForm.RealRow.mass,Fin.sum_univ_four,Matrix.cons_val,sv,sw]; ring
  have strict (r : S.RealRow) : r.mass < o.mass := by
    let R : Fin 4 → ℝ := ![1,r.v,r.w,r.w]
    let g (i : SimpleClass C) := R (x.symm i)
    have gr (i) : g (x i) = R i := by simp [g]
    have gu : g (fusionUnitClass ℂ) = 1 := by rw [← u,gr]; rfl
    have prod (i j) : g i*g j=∑ k,(signedCoefficient C i j k:ℝ)*g k := by
      obtain ⟨i,rfl⟩ := x.surjective i; obtain ⟨j,rfl⟩ := x.surjective j
      rw [←x.sum_comp]
      simp only [gr,ts,PairForm.table,dualPairTable_intCast,Int.cast_id]
      exact r.mult i j
    have h := signed_global_lt C none g gu prod
    rw [←x.sum_comp,Dval] at h
    change (∑ i : Fin 4, g (x i)^2) < o.mass at h
    simp only [gr,Fin.sum_univ_four,R,Matrix.cons_val] at h
    change 1+r.v^2+2*r.w^2 < o.mass
    linarith only [h]
  have parity (i j k) : S.table i j k ≡ (O.table i j k : ℤ) [ZMOD 2] := by
    rw [←ts,←htO]
    exact (signedCoefficient_bounds C (x i) (x j) (x k)).2
  have pos (i) : 0 < (dimension C i).re := by
    obtain ⟨r,hr,eq⟩ := positive_rep i
    change dimension C i=(r:ℂ) at eq
    simpa [eq] using hr
  refine ⟨{
    O := O
    S := S
    o := o
    s := s
    L := L
    σ := σ
    degree := deg
    ordinaryField := (ordinary_field_eq C x u dual none O ordRow Dval).symm
    signedField := ?_
    moved := by rw [hD]; exact move
    traceNorm := tr
    ordinaryPositive := ⟨vp,wp⟩
    signedPositive := ⟨by rw [← Complex.ofReal_re s.v,sv]; exact pos _, by rw [← Complex.ofReal_re s.w,sw]; exact pos _⟩
    rankBound := by change 4 ≤ 1+v^2+2*w^2; rw [←Dval]; exact four_le_globalFPDim C x u dual
    codegreeBound := by change (O.g:ℝ) ≤ 1+v^2+2*w^2; rw [←Dval]; exact pairCodegree_le_globalFPDim C x O htO
    strict := strict
    integralD := ?_
    integralV := sv ▸ dimension_integral C _
    integralW := sw ▸ dimension_integral C _
    quotient := ?_
    mixed := ?_
    repeated := ?_
    traceParity := (parity 2 2 2).sub (parity 2 2 3)
    selfParity := (parity 1 2 2).sub (parity 1 2 3) }⟩
  · dsimp [L]; rw [sv,sw]
  · rw [hD]
    exact (globalFPDim_integral C).map (IsScalarTower.toAlgHom ℤ ℝ ℂ)
  · rw [hD,E]
    have h := dimension_quotient C (fun i => comparison.app i.rep)
    rwa [dimension_sum_square] at h
  · rw [hD,E]
    exact dimension_div_conjugate_fp C σ
  · rw [E]
    exact dimension_div_pairCodegree C x u dual a b c d e f tab eq

end DualPairCover
end CatLib.RankFour
