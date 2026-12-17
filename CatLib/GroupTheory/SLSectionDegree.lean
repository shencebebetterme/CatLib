/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:21:27 +08:00
-/
module

public import CatLib.GroupTheory.FusedDegree
public import CatLib.GroupTheory.PSLPrimeCriterion
public import CatLib.GroupTheory.SolvableRadical

/-! # Permutation degree of a group containing a section of SL

In rank at least two, all nonzero translations in the upper
unipotent block of SL are conjugate. Orbit counting for that block
gives the full field-size power as a lower bound on the degree.
-/

public section
namespace CatLib.PSLPrime

open Module Subgroup
open scoped MatrixGroups commutatorElement

variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] {n d r : ℕ}
    (β : Basis (Fin n) F (Space F E r))

/-- Shearing along the difference between two vectors of the same
nonzero height takes one to the other. -/
theorem translation_conj_of_height {a b : E} (l : E →ₗ[F] F)
    (ha : l a = 1) (hb : l b = 1) :
    IsConj (translation β a) (translation β b) := by
  let c := ⁅translation β (b-a), opposite β l⁆
  refine isConj_iff.mpr ⟨c, ?_⟩
  change MulAut.conj c (translation β a) = _
  rw [conj_eq_commutatorElement_mul, show ⁅c, translation β a⁆ = translation β (b-a)
    from translation_commutator β (by rw [map_sub, hb, ha, sub_self]) ha,
    ← translation_add, sub_add_cancel]

theorem translation_conj_basis (e : Basis (Fin d) F E) (hd : 1 < d) {a : E} (ha : a ≠ 0) :
    IsConj (translation β a) (translation β (e ⟨0,by omega⟩)) := by
  obtain ⟨i,hi⟩ : ∃ i, e.coord i a ≠ 0 := by
    by_contra! all
    apply ha
    apply e.ext_elem
    intro i
    simpa only [Basis.coord_apply, map_zero, Finsupp.zero_apply] using all i
  let k : Fin d := ⟨0,by omega⟩
  let j : Fin d := if i = k then ⟨1,hd⟩ else k
  have ij : i ≠ j := by
    unfold j
    split
    · next h => rw [h]; simp [k]
    · assumption
  let l := ((1 - e.coord j a) / e.coord i a) • e.coord i + e.coord j
  have la : l a = 1 := by
    simp only [l, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hi, sub_add_cancel]
  have lj : l (e j) = 1 := by simp [l, Basis.coord_apply, ij]
  apply (translation_conj_of_height β l la lj).trans
  change IsConj _ (translation β (e k))
  by_cases jk : j = k
  · rw [jk]
  · exact translation_conj_of_height β (e.coord j + e.coord k)
      (by simp [Basis.coord_apply, Ne.symm jk]) (by simp [Basis.coord_apply, jk])

/-- A degree bound over every finite field, allowing a central quotient
of SL as a subgroup of a larger group. -/
theorem solvable_degree {S : Type*} [Group S] [Finite S] (hn : 3 ≤ n)
    (f : SL(n,F) →* S) (cent : f.ker ≤ center SL(n,F))
    (J : Subgroup S) (sol : Group.IsSolvable J) : Nat.card F ^ (n-1) ≤ J.index := by
  obtain ⟨E,_,_,_,_,dim,card⟩ := exists_extension F (show 0 < n-1 by omega)
  let β := spaceBasis F E dim (show n-1 < n by omega)
  let e := finBasisOfFinrankEq F E dim
  let π := QuotientGroup.mk' (center SL(n,F))
  have : Group.IsSolvable f.ker :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective cent)
  let K := J.comap f
  have : Group.IsSolvable K := solvable_comap f J
  have ks := Group.isSolvable_of_surjective (π.subgroupMap_surjective K)
  obtain ⟨u,nu,moves⟩ := translation_moves β e (by omega)
  have ne : u ≠ 0 := by rintro rfl; exact nu (by rw [translation_zero, map_one])
  let t : Multiplicative E →* PSL(n,F) :=
    { toFun a := π (translation β a.toAdd)
      map_one' := by rw [show Multiplicative.toAdd 1 = (0:E) from rfl, translation_zero, map_one]
      map_mul' a b := by rw [show (a*b).toAdd = a.toAdd + b.toAdd from rfl, translation_add, map_mul] }
  have fused (a : Multiplicative E) (ha : a ≠ 1) : IsConj (t a) (t (.ofAdd u)) :=
    π.map_isConj ((translation_conj_basis β e (by omega) (a := a.toAdd) ha).trans
      (translation_conj_basis β e (by omega) ne).symm)
  have le : (K.map π).index ≤ K.index :=
    Nat.le_of_dvd Nat.card_pos (K.index_map_dvd (QuotientGroup.mk'_surjective _))
  have le' : K.index ≤ J.index := by
    rw [show K = J.comap f from rfl, index_comap, ← J.relIndex_top_right]
    exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)
  rw [← card]
  exact (card_le_of_fused t (.ofAdd u) fused (moves _ ks)).trans (le.trans le')

end CatLib.PSLPrime
