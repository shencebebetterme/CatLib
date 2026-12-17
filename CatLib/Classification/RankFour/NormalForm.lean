/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.Classification.RankFour.Associativity
public import Mathlib.Data.Fintype.EquivFin

/-! # The self-dual normal form for an arbitrary rank-four fusion category -/

@[expose] public section

namespace CatLib.RankFour

/-- Read off the ten unordered nonunit coefficients, and extend them using the
self-dual presentation. This definition can be evaluated on any numbered table. -/
def selfDualPresentation (t : FusionTable 4) : FusionTable 4 :=
  selfDualTable (t 1 1 1) (t 1 1 2) (t 1 1 3) (t 1 2 2) (t 1 2 3)
    (t 1 3 3) (t 2 2 2) (t 2 2 3) (t 2 3 3) (t 3 3 3)

/-- With self-dual basis the coefficient tensor is symmetric: associativity
paired with the unit cycles its indices, while duality exchanges its inputs. -/
theorem selfDual_normal_form (t : FusionTable 4) (h : t.Laws 0 id) :
    t = selfDualPresentation t := by
  have cycle (i j k : Fin 4) : t i j k = t j k i := h.coeff_cyclic i j k
  obtain ⟨unitL,unitR,_,pairing,anti,_⟩ := h
  simp only [id_eq] at pairing anti
  have swap (i j k : Fin 4) : t i j k = t i k j :=
    (cycle i j k).trans ((anti j k i).trans (cycle i k j).symm)
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [selfDualPresentation, selfDualTable, Matrix.cons_val, unitL, unitR, pairing, anti, swap]

/-- Duality in the ordering `1,X,Y,Y*`. -/
def pairDual : Fin 4 → Fin 4 := ![0,1,3,2]

/-- With cyclic symmetry and duality alone, the two oriented triples have
coefficients `c` and `q`. Associativity will force their equality. -/
private def beforeAssociativity (a b c d e f q : ℕ) : FusionTable 4 :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![1,a,b,b], ![0,b,c,d], ![0,b,d,q]],
    ![![0,0,1,0], ![0,b,q,d], ![0,d,e,f], ![1,c,e,e]],
    ![![0,0,0,1], ![0,b,d,c], ![1,q,e,e], ![0,d,f,e]]]

/-- The six coefficients describing a table with one nontrivial dual pair. -/
def dualPairPresentation (t : FusionTable 4) : FusionTable 4 :=
  dualPairTable (t 1 1 1) (t 1 1 2) (t 1 2 2) (t 1 2 3) (t 2 2 2) (t 2 2 3)

/-- The dual-pair normal form follows from the based-ring laws alone. The
coefficient of `Y` in `(Y Y*) Y = Y (Y* Y)` equates the squares of the two
possible oriented coefficients, which are both natural numbers. -/
theorem dualPair_normal_form (t : FusionTable 4) (h : t.Laws 0 pairDual) :
    t = dualPairPresentation t := by
  have cyclic := h.coeff_cyclic
  obtain ⟨unitL,unitR,inv,pairing,anti,assoc⟩ := h
  have cycle (i j k : Fin 4) : t i j k = t j (pairDual k) (pairDual i) := by
    simpa only [inv] using cyclic i j (pairDual k)
  have twice (i j k : Fin 4) : t i j k = t (pairDual k) i (pairDual j) := by
    simpa only [inv] using (cycle i j k).trans (cycle _ _ _)
  let a := t 1 1 1
  let b := t 1 1 2
  let c := t 1 2 2
  let d := t 1 2 3
  let e := t 2 2 2
  let f := t 2 2 3
  let q := t 1 3 3
  have shape : t = beforeAssociativity a b c d e f q := by
    funext i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [beforeAssociativity, Matrix.cons_val, unitL, unitR, pairing, pairDual,
        a, b, c, d, e, f, q] <;>
      first | exact cycle _ _ _ | exact twice _ _ _ | exact anti _ _ _
            | exact (cycle _ _ _).trans (anti _ _ _) | exact (twice _ _ _).trans (anti _ _ _)
  have square := assoc 2 3 2 2
  rw [shape] at square
  norm_num [beforeAssociativity, Fin.sum_univ_four, Matrix.cons_val] at square
  have hqc : q = c := (Nat.mul_self_inj).mp (by omega)
  calc
    t = beforeAssociativity a b c d e f q := shape
    _ = dualPairPresentation t := by rw [hqc]; rfl

open CategoryTheory CatLib

variable (K : Type*) [Field K] {C : Type*} [Category* C] [FusionCategory K C]
  [IsAlgClosed K] [Fintype (SimpleClass C)]

/-- For any such category, numbering the unit first makes its ten coefficients
a complete description of its Grothendieck table whenever all simples are self-dual. -/
theorem category_selfDual_normal_form (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass K)
    (hd : ∀ i, fusionDualClass K (e i) = e i) :
    categoryTable K e = selfDualPresentation (categoryTable K e) := by
  apply selfDual_normal_form
  simpa [← hu, hd, Function.id_def] using categoryTable_laws K e

/-- For any rank-four category with a dual pair, the six entries already determine
its entire Grothendieck table in a basis numbering compatible with that pair. -/
theorem category_dualPair_normal_form (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass K)
    (hd : ∀ i, fusionDualClass K (e i) = e (pairDual i)) :
    categoryTable K e = dualPairPresentation (categoryTable K e) := by
  apply dualPair_normal_form
  simpa [← hu, hd] using categoryTable_laws K e

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem number_duality :
    ∀ (u : Fin 4) (d : Fin 4 → Fin 4), (∀ i, d (d i) = i) → d u = u →
      ∃ p : Equiv.Perm (Fin 4), p 0 = u ∧
        ((∀ i, d (p i) = p i) ∨ (∀ i, d (p i) = p (pairDual i))) := by
  decide +kernel

/-- Number the four simples so duality fixes the unit and either fixes all
four labels or exchanges precisely the last two. -/
theorem category_number_duality (hrank : Fintype.card (SimpleClass C) = 4) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass K ∧
      ((∀ i, fusionDualClass K (e i) = e i) ∨
       (∀ i, fusionDualClass K (e i) = e (pairDual i))) := by
  let base := (Fintype.equivFinOfCardEq hrank).symm
  let u := base.symm (fusionUnitClass K)
  let d := fun i => base.symm (fusionDualClass K (base i))
  obtain ⟨unitL,_,inv,pairing,_,_⟩ := categoryTable_laws K base
  have hu : d u = u := by
    by_contra hne
    have hu₁ := unitL u u
    have hu₂ := pairing u u
    change categoryTable K base u u u = (if d u = u then 1 else 0) at hu₂
    simp [hne] at hu₂
    simp [u] at hu₁ hu₂
    omega
  obtain ⟨p,hp,h₁ | h₂⟩ := number_duality u d inv hu
  · have hu' : (p.trans base) 0 = fusionUnitClass K := by simp [hp, u]
    refine ⟨p.trans base, hu', Or.inl ?_⟩
    intro i
    simpa [d] using congrArg base (h₁ i)
  · have hu' : (p.trans base) 0 = fusionUnitClass K := by simp [hp, u]
    refine ⟨p.trans base, hu', Or.inr ?_⟩
    intro i
    simpa [d] using congrArg base (h₂ i)

/-- Every rank-four fusion category over an algebraically closed field admits
a numbering in one of the two census presentations. The ten or six parameters are
entries of its actual Grothendieck table. No choice of duality pattern is assumed. -/
theorem category_normal_forms (hrank : Fintype.card (SimpleClass C) = 4) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass K ∧
      (categoryTable K e = selfDualPresentation (categoryTable K e) ∨
       categoryTable K e = dualPairPresentation (categoryTable K e)) := by
  obtain ⟨e, hu, hd | hd⟩ := category_number_duality K hrank
  · exact ⟨e, hu, Or.inl (category_selfDual_normal_form K e hu hd)⟩
  · exact ⟨e, hu, Or.inr (category_dualPair_normal_form K e hu hd)⟩

private theorem presentations_commute (t : FusionTable 4) :
    (∀ i j k, selfDualPresentation t i j k = selfDualPresentation t j i k) ∧
    (∀ i j k, dualPairPresentation t i j k = dualPairPresentation t j i k) := by
  constructor <;> intro i j k <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

/-- The self-dual branch of the integer search, without any size cutoff. -/
def InSelfDualCensus (t : FusionTable 4) : Prop :=
  ∃ a b c d e f g h i j : ℕ, t = selfDualTable a b c d e f g h i j ∧
    SelfDualEquations a b c d e f g h i j

/-- The dual-pair branch of the integer search, without any size cutoff. -/
def InDualPairCensus (t : FusionTable 4) : Prop :=
  ∃ a b c d e f : ℕ, t = dualPairTable a b c d e f ∧ DualPairEquations a b c d e f

/-- Every rank-four Grothendieck table occurs in one of the two systems of
integer equations used in the paper's census. -/
theorem category_census (hrank : Fintype.card (SimpleClass C) = 4) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass K ∧
      (InSelfDualCensus (categoryTable K e) ∨ InDualPairCensus (categoryTable K e)) := by
  obtain ⟨e,hu,h⟩ := category_normal_forms K hrank
  refine ⟨e, hu, ?_⟩
  let t := categoryTable K e
  have assoc := (categoryTable_laws K e).2.2.2.2.2
  have lift : Associative (fun i j k => (t i j k : ℤ)) := by
    intro i j k l
    simpa only [Nat.cast_sum, Nat.cast_mul] using congrArg Nat.cast (assoc i j k l) (β := ℤ)
  rcases h with hs | hp
  · change t = selfDualPresentation t at hs
    refine Or.inl ⟨_,_,_,_,_,_,_,_,_,_,hs, (selfDual_associative_iff ..).1 ?_⟩
    convert lift using 1
    funext i j k
    have eq := congrFun (congrFun (congrFun hs i) j) k
    rw [eq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · change t = dualPairPresentation t at hp
    refine Or.inr ⟨_,_,_,_,_,_,hp, (dualPair_associative_iff ..).1 ?_⟩
    convert lift using 1
    funext i j k
    have eq := congrFun (congrFun (congrFun hp i) j) k
    rw [eq]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

include K in
/-- The rank-four Grothendieck ring is commutative, including on arbitrary
virtual objects. Both normal forms are symmetric in the two input indices. -/
theorem grothendieckRing_mul_comm (hrank : Fintype.card (SimpleClass C) = 4)
    (x y : GrothendieckRing C) : x*y = y*x := by
  obtain ⟨e,_,hp⟩ := category_normal_forms K hrank
  have comm (i j k : Fin 4) : categoryTable K e i j k = categoryTable K e j i k := by
    rcases hp with hp | hp
    · rw [hp]
      exact (presentations_commute _).1 i j k
    · rw [hp]
      exact (presentations_commute _).2 i j k
  let b := fusionClassBasis (C := C) K
  have basis_comm (i j : SimpleClass C) : Commute (b i) (b j) := by
    change fusionClassBasis K i * fusionClassBasis K j = _
    rw [fusionClassBasis_mul, show b j * b i = _ from fusionClassBasis_mul K j i]
    apply Finset.sum_congr rfl
    intro k _
    have eq := comm (e.symm i) (e.symm j) (e.symm k)
    simp only [categoryTable, Equiv.apply_symm_apply] at eq
    rw [eq]
  have alg_comm (z w : fusionMatrixAlgebra (C := C) K) : Commute z w := by
    have h : Commute (∑ i, b.repr z i • b i) (∑ j, b.repr w j • b j) :=
      Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
        ((basis_comm i j).smul_left _).smul_right _
    simpa only [b.sum_repr] using h
  apply (grothendieckFusionEquiv K).injective
  rw [map_mul, map_mul]
  exact alg_comm _ _

end CatLib.RankFour
