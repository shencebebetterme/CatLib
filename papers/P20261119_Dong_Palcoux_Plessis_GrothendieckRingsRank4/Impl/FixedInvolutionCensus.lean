/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FixedInvolutionSearch
public import CatLib.Classification.RankFour.ExceptionalPivotalCategory
public import CatLib.Classification.RankFour.InvolutionModels
public import CatLib.Classification.RankFour.FixedEdgeExclusion

/-! # Classification of the interior fixed-involution fusion rules -/
@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization CatLib.FusionCenter
attribute [local instance] centerRigid

private theorem fixedInterior_outputs {a b c d : ℕ} (ha : a<60) (hb : b<60) (hc : c<60)
    (hd : d<60) (bpos : b≠0) (cpos : c≠0) (assoc : 2+a*c+b*d=b^2+c^2)
    (bp : belowCutoff (fixedParameters a b c d) 3600=true)
    (dn : ordinaryCodegreeSieve (coefficients (fixedParameters a b c d).casimir)=true)
    (ar : sphericalArithmeticTest (fixedParameters a b c d)=true) :
    a=0 ∧ b=1 ∧ c=1 ∧ d=0 := by
  have check := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp fixed_interior_computation _ (List.mem_range.mpr ha))
      _ (List.mem_range.mpr hb)) _ (List.mem_range.mpr hc)
  have recover : (b^2+c^2-(2+a*c))/b=d := by
    rw [←assoc,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero bpos)]
  simpa only [fixedInteriorCheck,recover,bpos,cpos,not_le.mpr hd,assoc,ne_self_iff_false,
    false_or,ite_false,bp,dn,ar,Bool.not_true,Bool.false_or,decide_eq_true_eq] using check

private theorem represents_repD10 {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (e : Fin 4 ≃ SimpleClass C) {a b c d : ℕ}
    (ht : categoryTable ℂ e=fixedInvolutionTable a b c d)
    (h : a=0 ∧ b=1 ∧ c=1 ∧ d=0) : Model.repD10.Represents C := by
  apply (Model.repD10.represents_iff e).mpr
  rw [ht,h.1,h.2.1,h.2.2.1,h.2.2.2]
  exact ⟨Equiv.refl _,fun _ _ _ => rfl⟩

/-- Interior fixed-involution tables of actual self-dual spherical categories
are precisely the dihedral candidate in Table 1. -/
theorem fixed_interior_listed {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) {a b c d : ℕ}
    (ht : categoryTable ℂ e=fixedInvolutionTable a b c d) (hb : b≠0) (hc : c≠0) :
    Model.repD10.Represents C := by
  classical
  let t := categoryTable ℂ e
  let P := fixedParameters a b c d
  have read : Parameters.read (ordinaryTensor e)=P := by
    simp [Parameters.read,ordinaryTensor,ht,fixedInvolutionTable,selfDualTable,fixedParameters,P,Matrix.cons_val]
  have rank : Fintype.card (SimpleClass C)=4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have cut : t.globalFPDim < 3600 := (categoryTable_globalFPDim ℂ e).trans_lt
    (selfDual_globalFPDim_lt_3600 sd rank p hs)
  have dual (i) : fusionDualClass ℂ (e i)=e i := by
    let := simple_rightDual ℂ (e i).rep
    exact ((SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e i)))).symm
  have laws : t.Laws 0 id := by simpa [←hu,dual,Function.id_def,t] using categoryTable_laws ℂ e
  have eq := laws.assoc 2 2 3 3
  simp [t,ht,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at eq
  have assoc : 2+a*c+b*d=b^2+c^2 := by nlinarith only [eq]
  have search (i j k : Fin 4) : t i j k<60 := by
    have le := laws.coefficient_le_fpDim i j k
    have sq : (t.fpDim i)^2≤t.globalFPDim := Finset.single_le_sum
      (fun l _ => sq_nonneg (t.fpDim l)) (Finset.mem_univ i)
    by_contra! bad
    have lower : (60:ℝ)≤t i j k := by exact_mod_cast bad
    nlinarith only [cut,sq,le,lower,sq_nonneg (t.fpDim i-60)]
  have a' : a<60 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 2 2 2
  have b' : b<60 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 2 2 3
  have c' : c<60 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 2 3 3
  have d' : d<60 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 3 3 3
  have bp : belowCutoff P 3600=true := belowCutoff_of_globalFPDim laws P (fun i j k => by
    rw [←read,read_ordinaryTensor sd e hu]; rfl) _ cut
  have dn := category_ordinaryCodegreeSieve sd e hu
  rw [read] at dn
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (CategoryTheory.Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center C))
  obtain ⟨h,mem,_,hn,hm⟩ := actual_spherical_arithmetic_factor sd e hu p hs
  have ar : sphericalArithmeticTest P=true := by
    rw [←read]
    exact List.any_eq_true.mpr ⟨h,mem,Bool.and_eq_true_iff.mpr ⟨hn,hm⟩⟩
  exact represents_repD10 e ht (fixedInterior_outputs a' b' c' d' hb hc assoc bp dn ar)

private theorem fixed_swap_edge (a : ℕ) (i j k : Fin 4) :
    let s := Equiv.swap (2:Fin 4) 3
    fixedInvolutionTable a 2 0 1 (s i) (s j) (s k)=fixedInvolutionTable 1 0 2 a i j k := by
  revert i j k
  simp (config := {decide := true}) [Fin.forall_fin_succ,Equiv.swap_apply_def,
    fixedInvolutionTable,selfDualTable,Matrix.cons_val]

/-- If one mixed coefficient is zero, associativity fixes the smaller simple's
square. This leaves just the one-parameter family 1,0,2,d up to exchanging
the two noninvertible labels. -/
theorem fixed_edge_normalization {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    {a b c d : ℕ} (ht : categoryTable ℂ e=fixedInvolutionTable a b c d) (edge : b=0 ∨ c=0) :
    ∃ (f : Fin 4 ≃ SimpleClass C) (n : ℕ), f 0=fusionUnitClass ℂ ∧
      categoryTable ℂ f=fixedInvolutionTable 1 0 2 n := by
  have h := (categoryTable_laws ℂ e).assoc 2 2 3 3
  rw [ht] at h
  simp [fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at h
  have et (u v : ℕ) (h : 2+u*v=v^2) : u=1 ∧ v=2 := by
    have lt : u<v := by
      by_contra! bad
      nlinarith only [Nat.mul_le_mul_right v bad,h]
    have le : v≤2 := by nlinarith only [Nat.mul_le_mul_right v (show u+1≤v by omega),h]
    interval_cases v <;> simp at h ⊢ <;> omega
  rcases edge with rfl | rfl
  · obtain ⟨rfl,rfl⟩ := et a c (by nlinarith only [h])
    exact ⟨e,d,hu,ht⟩
  · obtain ⟨rfl,rfl⟩ := et d b (by nlinarith only [h])
    let s := Equiv.swap (2:Fin 4) 3
    refine ⟨s.trans e,a,?_,?_⟩
    · simpa [s,Equiv.swap_apply_def] using hu
    · funext i j k
      change categoryTable ℂ e (s i) (s j) (s k)=_
      rw [ht]
      exact fixed_swap_edge a i j k

/-- A fixed nontrivial involution in the self-dual rank-four fusion rules
forces the based Grothendieck ring of the dihedral group of order ten. -/
theorem fixed_involution_listed {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) {a b c d : ℕ}
    (ht : categoryTable ℂ e=fixedInvolutionTable a b c d) : Model.repD10.Represents C := by
  by_cases edge : b=0 ∨ c=0
  · obtain ⟨f,n,un,tab⟩ := fixed_edge_normalization e hu ht edge
    exact (fixed_edge_exclusion sd f un p hs tab).elim
  · push Not at edge
    exact fixed_interior_listed sd e hu p hs ht edge.1 edge.2

end Papers.Rank4
