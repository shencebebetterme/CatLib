/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionRing.Table.CoefficientBound

public import CatLib.Classification.RankFour.Census.FixedSearch
public import CatLib.Classification.RankFour.Sphericality
public import CatLib.Classification.RankFour.InvolutionModels
public import CatLib.Classification.RankFour.FixedEdgeExclusion

/-! # Classification of the interior fixed-involution fusion rules

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §6 (v2).
-/
@[expose] public section
namespace CatLib.RankFour
open CategoryTheory CatLib CatLib.RankFour CatLib.SelfDualSphericalization CatLib.FusionCenter
open Census

/-- The dichotomy in the coordinates used by the fusion-rule search. -/
theorem perron_or_fibonacci {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (rank : Fintype.card (SimpleClass C) = 4)
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) =
      (fusionGlobalFPDim (C := C) ℂ : ℂ)) ∨ Model.fibonacciSquared.Represents C := by
  let s := simpleDoubleDualIso (C := C) ℂ
  rw [← intrinsic_eq_spherical s p hs]
  exact (dimension_dichotomy_of_rank_four
    (by rwa [Nat.card_eq_fintype_card]) s).2.imp_right (fun h => h.2.1)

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
  obtain ⟨σ,hp⟩ | fib := perron_or_fibonacci rank p hs
  case inr =>
    obtain ⟨π,iso⟩ := (Model.fibonacciSquared.represents_iff e).mp fib
    obtain ⟨i,h⟩ := π.surjective 1
    have val := iso i i i
    rw [h,ht] at val
    have nz : ∀ j, Model.fibonacciSquared.table j j j ≠ 0 := by decide +kernel
    exact (nz i val).elim
  have cut : t.globalFPDim < 177 := by
    have small := fixed_dimension_bound sd e hu p hs σ read
    rw [hp,Complex.ofReal_re] at small
    exact (categoryTable_globalFPDim ℂ e).trans_lt small
  have laws : t.Laws 0 id := laws_of_selfDual sd e hu
  have eq := laws.assoc 2 2 3 3
  simp [t,ht,fixedInvolutionTable,selfDualTable,Fin.sum_univ_four,Matrix.cons_val] at eq
  have assoc : 2+a*c+b*d=b^2+c^2 := by nlinarith only [eq]
  have search (i j k : Fin 4) : t i j k<14 := by
    exact Nat.lt_succ_of_le (laws.coefficient_le_of_globalFPDim_lt 13
      (cut.trans_le (by norm_num)) i j k)
  have a' : a<14 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 2 2 2
  have b' : b<14 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 2 2 3
  have c' : c<14 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 2 3 3
  have d' : d<14 := by simpa [t,ht,fixedInvolutionTable,selfDualTable,Matrix.cons_val] using search 3 3 3
  have moment := perronTest_of_global sd e hu p hs σ hp
  have dn := avoids_forbidden sd e hu
  rw [read] at moment dn
  exact represents_repD10 e ht (fixed_interior_outputs a' b' c' d' hb hc assoc moment dn)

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

end CatLib.RankFour
