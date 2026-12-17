/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:55:56 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.CharacterConstituents
public import CatLib.Classification.RankFour.DualPairPivotalRow
public import CatLib.Classification.RankFour.NearGroupIndicatorField
public import CatLib.Classification.RankThree.Moments.CenterFirstMoment
public import CatLib.FusionCategory.Center.TwistMeasure

/-! # The four forced twist-one atoms of the C₃ near-group table -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib FusionCenter CharacterProjector
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) {m : ℕ}
  (tab : categoryTable ℂ e=dualPairTable m 1 0 0 0 1)

include hu tab in
/-- Every pivotal dimension row in this table has the form (1,δ,1,1). -/
theorem nearGroup_pivotal_row (p : PivotalStructure C) :
    ∃ d : ℂ, d^2=m*d+3 ∧ ∀ i, pivotalDimension ℂ p (e i).rep=![1,d,1,1] i := by
  let v (i : Fin 4) := pivotalDimension ℂ p (e i).rep
  have unit : v 0=1 := by
    dsimp [v]; rw [hu]
    exact (congrArg _ (pivotalDimension_iso p (fusionUnitClassRepIso ℂ))).trans (pivotalDimension_unit p)
  have mul (i j : Fin 4) : v i*v j=∑ l,(categoryTable ℂ e i j l:ℂ)*v l := by
    dsimp only [v]
    simp only [←pivotalCharacter_of,←map_mul,categoryTable_grothendieck_mul ℂ e]
    simp [zsmul_eq_mul]
  have nz : v 1≠0 := simple_quantumDimension_ne_zero (X:=(e 1).rep) ℂ (p.iso.app (e 1).rep)
  have g (i : Fin 4) (h : i=2 ∨ i=3) : v i=1 := by
    apply mul_left_cancel₀ nz
    rw [mul_one]
    have step := mul 1 i
    rw [tab] at step
    rcases h with rfl|rfl <;> simpa [Fin.sum_univ_four,dualPairTable] using step
  have g2 := g 2 (Or.inl rfl)
  have g3 := g 3 (Or.inr rfl)
  refine ⟨v 1,?_,?_⟩
  · have h := mul 1 1
    rw [tab] at h
    simp [Fin.sum_univ_four,dualPairTable,unit,g2,g3] at h
    linear_combination h
  · intro i
    fin_cases i <;> first | exact unit | rfl | exact g2 | exact g3

private theorem atom_identity {d q t : ℂ} (s : d+q=t) (prod : d*q= -3) (h : t^2+12≠0) :
    (3+d^2)⁻¹^2+(3+q^2)⁻¹^2+2/9=1/3-2/(3*(t^2+12)) := by
  let A := 3+d^2
  let B := 3+q^2
  have sum : A+B=t^2+12 := by dsimp [A,B]; rw [←s]; linear_combination -2*prod
  have norm : A*B=3*(t^2+12) := by
    dsimp [A,B]; rw [←s]; linear_combination (d*q-9)*prod
  have nz : A*B≠0 := norm ▸ mul_ne_zero (by norm_num) h
  have sInv : A⁻¹+B⁻¹=1/3 := by
    field_simp [left_ne_zero_of_mul nz,right_ne_zero_of_mul nz]
    linear_combination 3*sum-norm
  have pInv : A⁻¹*B⁻¹=1/(3*(t^2+12)) := by rw [←norm]; ring
  change A⁻¹^2+B⁻¹^2+2/9=_
  calc
    _ = (A⁻¹+B⁻¹)^2-2*(A⁻¹*B⁻¹)+2/9 := by ring
    _ = _ := by rw [sInv,pInv]; ring

variable [IsFusionCategory ℂ (CategoryTheory.Center C)] [Fintype (SimpleClass (CategoryTheory.Center C))]

include hu tab in
/-- The four characters of the near-group ring force the stated lower bound
on the twist-one mass at every Galois embedding. -/
theorem nearGroup_forced_atom (p : PivotalStructure C) (hs : p.IsSpherical)
    (dual : ∀ i, fusionDualClass ℂ (e i)=e (pairDual i)) (σ : ℂ ≃ₐ[ℚ] ℂ) :
    1/3-2/(3*((m:ℝ)^2+12)) ≤ ∑ b,if twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b=1
      then (σ (centerWeight p b)).re else 0 := by
  classical
  let d : ℝ := (m+Real.sqrt ((m:ℝ)^2+12))/2
  let q : ℝ := (m:ℝ)-d
  have radical := Real.sq_sqrt (show 0 ≤ (m:ℝ)^2+12 by positivity)
  have ds : d^2=m*d+3 := by dsimp [d]; nlinarith only [radical]
  have qs : q^2=m*q+3 := by dsimp [q]; nlinarith only [ds]
  have dq : d*q= -3 := by dsimp [q]; nlinarith only [ds]
  have diff : (d:ℂ)≠q := by
    have lt : q<d := by dsimp [q,d]; linarith only [Real.sqrt_pos.mpr (show 0<(m:ℝ)^2+12 by positivity)]
    exact_mod_cast lt.ne'
  have dd : (d:ℂ)≠0 := by exact_mod_cast (left_ne_zero_of_mul (show d*q≠0 by rw [dq]; norm_num))
  have qq : (q:ℂ)≠0 := by exact_mod_cast (right_ne_zero_of_mul (show d*q≠0 by rw [dq]; norm_num))
  have eqs : DualPairEquations (m:ℤ) 1 0 0 0 1 := by simp [DualPairEquations]
  obtain ⟨w,nw,wrow,wcode⟩ := nonreal_character_pair eqs
  let R : Fin 4 → Fin 4 → ℂ := ![![1,d,1,1],![1,q,1,1],![1,0,w,star w],![1,0,star w,w]]
  have realrow (x : ℝ) (sq : x^2=m*x+3) (i j : Fin 4) :
      (![1,(x:ℂ),1,1] : Fin 4 → ℂ) i * ![1,(x:ℂ),1,1] j =
        ∑ l,(categoryTable ℂ e i j l:ℂ)*![1,(x:ℂ),1,1] l := by
    rw [tab]
    have cx : (x:ℂ)^2=m*(x:ℂ)+3 := by exact_mod_cast sq
    fin_cases i <;> fin_cases j <;> norm_num [dualPairTable, Fin.sum_univ_four,Matrix.cons_val] <;>
      linear_combination cx
  have wrow' (i j : Fin 4) : R 2 i * R 2 j = ∑ l,(categoryTable ℂ e i j l:ℂ)*R 2 l := by
    have h := wrow i j
    rw [tab]
    fin_cases i <;> fin_cases j <;>
      simp [R,dualPairTable,Fin.sum_univ_four,Matrix.cons_val]
    all_goals simpa [R,dualPairTable,Fin.sum_univ_four,Matrix.cons_val] using h
  have rows (t i j : Fin 4) : R t i * R t j=∑ l,(categoryTable ℂ e i j l:ℂ)*R t l := by
    fin_cases t
    · exact realrow d ds i j
    · exact realrow q qs i j
    · exact wrow' i j
    · change R 3 i * R 3 j=∑ l,(categoryTable ℂ e i j l:ℂ)*R 3 l
      have ident (v : Fin 4) : (starRingEnd ℂ) (R 2 v)=R 3 v := by fin_cases v <;> simp [R,Matrix.cons_val]
      simpa only [map_mul,map_sum,ident,map_natCast] using congrArg (starRingEnd ℂ) (wrow' i j)
  choose χ vals using fun t => ModularDimension.character_of_table e (R t) (by
    rw [←hu,e.symm_apply_apply]; fin_cases t <;> exact one_ne_zero) (rows t)
  have sep (i j : Fin 4) (ne : i≠j) : ∃ l : SimpleClass C, χ i (GrothendieckRing.of l.rep)≠χ j (GrothendieckRing.of l.rep) := by
    have atLabel (v : Fin 4) (h : R i v≠R j v) : ∃ l : SimpleClass C, χ i (GrothendieckRing.of l.rep)≠χ j (GrothendieckRing.of l.rep) :=
      ⟨e v,by rwa [vals,vals]⟩
    fin_cases i <;> fin_cases j <;> first
      | contradiction
      | exact atLabel 1 diff
      | exact atLabel 1 diff.symm
      | exact atLabel 1 dd
      | exact atLabel 1 dd.symm
      | exact atLabel 1 qq
      | exact atLabel 1 qq.symm
      | exact atLabel 2 nw
      | exact atLabel 2 nw.symm
  let f : Fin 4 → ℝ := ![3+d^2,3+q^2,3,3]
  have code (t : Fin 4) : dualCodegree (χ t)=(f t:ℂ) := by
    unfold dualCodegree
    rw [←e.sum_comp]
    have eval (i : Fin 4) : χ t (GrothendieckRing.of ((e i).repᘁ:C))=R t (pairDual i) := by
      let := simple_rightDual ℂ (e i).rep
      let iso := (SimpleClass.repOfIso ((e i).repᘁ : C)).symm ≪≫ eqToIso (congrArg SimpleClass.rep (dual i))
      rw [GrothendieckRing.of_iso iso,vals]
    simp only [vals,eval,Fin.sum_univ_four]
    have nonreal : 1+w*star w+star w*w=3 := by
      simpa [pairCodegree,Fin.sum_univ_four,Matrix.cons_val,add_assoc] using wcode
    change 1+w*(starRingEnd ℂ w)+(starRingEnd ℂ w)*w=3 at nonreal
    fin_cases t <;> simp [f,R,Matrix.cons_val,pairDual] <;>
      first | (solve | ring) | linear_combination nonreal
  have nz (i : Fin 4) : dualCodegree (χ i)≠0 := by
    rw [code,Complex.ofReal_ne_zero]
    fin_cases i <;> simp [f,Matrix.cons_val] <;> positivity
  obtain ⟨b,ev⟩ := InducedUnit.character_constituents_at p hs σ χ sep nz
  let r := ribbonCenterOfSpherical ℂ p hs
  let F (j : SimpleClass (CategoryTheory.Center C)) := if twistScalar ℂ r j=1 then (σ (centerWeight p j)).re else 0
  let B := b.trans (Function.Embedding.subtype (fun j => j∈inducedUnitSupport (C:=C)))
  have val (i) : F (B i)=(f i)⁻¹^2 := by
    have twist := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) (b i).1 (b i).2
    change (if twistScalar ℂ r (b i).1=1 then _ else _) = _
    rw [ite_eq_left twist]
    change (σ ((pivotalDimension ℂ p (b i).1.rep.1 / _)^2)).re=_
    rw [map_pow,map_div₀,ev,div_right_comm,div_self ((_root_.map_ne_zero σ).mpr (sphericalGlobalDimension_ne_zero p hs)),
      one_div,code,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_re]
  have pos (j) : 0≤F j := by
    dsimp [F]; split_ifs
    · exact ((centerMeasure_properties p hs).2.1 σ j).1
    · exact le_rfl
  have identity := atom_identity (d:=(d:ℂ)) (q:=(q:ℂ)) (t:=(m:ℂ)) (by dsimp [q]; push_cast; ring)
    (by exact_mod_cast dq) (by exact_mod_cast (show (m:ℝ)^2+12≠0 by positivity))
  calc
    _ = ∑ i, F (B i) := by
      simp only [val,Fin.sum_univ_four]
      change _ = (3+d^2)⁻¹^2+(3+q^2)⁻¹^2+(3:ℝ)⁻¹^2+(3:ℝ)⁻¹^2
      have h : (3+d^2)⁻¹^2+(3+q^2)⁻¹^2+2/9=1/3-2/(3*((m:ℝ)^2+12)) := by
        apply Complex.ofReal_injective
        push_cast
        exact identity
      linarith only [h]
    _ = ∑ j ∈ Finset.univ.map B,F j := (Finset.sum_map _ B F).symm
    _ ≤ ∑ j,F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pos j)

end CatLib.RankFour
