/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.SignedAssociativity
public import CatLib.Classification.RankFour.Signs
public import CatLib.Models.RankFour.Catalog
public import CatLib.Classification.RankFour.NormalForm

/-! # Spherical descent from the signed rank-four Casimir trace

For an actual complex fusion category with four self-dual simples, the
canonical spherical cover supplies an associative signed multiplication
table. If its Casimir trace equals the ordinary one, the basis signs from
absolute rigidity select a tensor-closed system of lifts. For multiplicity-
free tables equality follows entry by entry from the parity of the lifts.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
open CatLib.SelfDualSphericalization
open scoped Classical
namespace CatLib.RankFour

abbrev SignedTensor := Fin 4 → Fin 4 → Fin 4 → ℤ

/-- The ten nonunit coefficients in the source's order. -/
def Parameters.read (t : SignedTensor) : Parameters :=
  ⟨t 1 1 1,t 1 1 2,t 1 1 3,t 1 2 2,t 1 2 3,t 1 3 3,t 2 2 2,t 2 2 3,t 2 3 3,t 3 3 3⟩

private theorem read_tensor (t : SignedTensor) (unit : ∀ i j, t i j 0 = if i=j then 1 else 0)
    (last : ∀ i j k, t i j k = t i k j) (outer : ∀ i j k, t i j k = t k j i) :
    (Parameters.read t).tensor = t := by
  have first (i j k) : t i j k = t j i k := (outer i j k).trans ((last k j i).trans (outer k i j))
  have ul (i j) : t 0 i j = if i=j then 1 else 0 := by rw [outer, unit]; simp [eq_comm]
  have ur (i j) : t i 0 j = if i=j then 1 else 0 := by rw [last, unit]
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Parameters.read,Parameters.tensor,selfDualTable,Matrix.cons_val,unit,ul,ur,first,last]

/-- Trace of the signed Casimir matrix in any numbering. -/
def casimirTrace (t : SignedTensor) : ℤ :=
  (∑ i, Matrix.of (t i) * (Matrix.of (t i)).transpose).trace

theorem casimirTrace_eq_sum (t : SignedTensor) : casimirTrace t = ∑ i, ∑ j, ∑ k, (t i j k)^2 := by
  rw [casimirTrace, Matrix.trace_sum]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, sq]

variable {C : Type*} [Category* C]

section
variable [Abelian C] [Linear ℂ C] [MonoidalCategory C]

/-- The integer-valued ordinary tensor, in the chosen numbering. -/
def ordinaryTensor (e : Fin 4 ≃ SimpleClass C) : SignedTensor :=
  fun i j k => (categoryTable ℂ e i j k : ℤ)

private theorem ordinary_trace_relabel (e f : Fin 4 ≃ SimpleClass C) :
    casimirTrace (ordinaryTensor e) = casimirTrace (ordinaryTensor f) := by
  let s := e.trans f.symm
  rw [casimirTrace_eq_sum,casimirTrace_eq_sum]
  apply Fintype.sum_equiv s
  intro i
  apply Fintype.sum_equiv s
  intro j
  apply Fintype.sum_equiv s
  intro k
  simp [ordinaryTensor,categoryTable,s]

end

variable [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The signed multiplication coefficients of the genuine spherical cover. -/
def signedTensor (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) : SignedTensor :=
  fun i j k => signedCoefficient sd (e i) (e j) (e k)

/-- Reading the ten entries reconstructs the full signed tensor of the cover. -/
theorem read_signedTensor (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) :
    (Parameters.read (signedTensor sd e)).tensor = signedTensor sd e := by
  apply read_tensor
  · intro i j; simp [signedTensor,hu,signedCoefficient_unit]
  · exact fun i j k => signedCoefficient_swap_last sd _ _ _
  · exact fun i j k => signedCoefficient_swap_outer sd _ _ _

/-- Reading the ordinary entries reconstructs the tensor for self-dual simples. -/
theorem read_ordinaryTensor (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) :
    (Parameters.read (ordinaryTensor e)).tensor = ordinaryTensor e := by
  apply read_tensor
  · intro i j
    have fixed : e j = fusionDualClass ℂ (e j) := by
      let := simple_rightDual ℂ (e j).rep
      exact (SimpleClass.of_rep _).symm.trans (SimpleClass.of_eq_iff.mpr (sd (e j)))
    simp [ordinaryTensor,categoryTable,hu,fusionMultiplicity_unit,← fixed]
  · intro i j k
    dsimp only [ordinaryTensor, categoryTable]
    exact_mod_cast fusionMultiplicity_swap_last (e i).rep (e j).rep (e k).rep (sd (e i)).some
  · intro i j k
    dsimp only [ordinaryTensor, categoryTable]
    exact_mod_cast fusionMultiplicity_swap_outer (e i).rep (e j).rep (e k).rep (sd (e j)).some

theorem signedTensor_associative (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) :
    Associative (signedTensor sd e) := by
  intro i j k l
  dsimp only [signedTensor]
  rw [e.sum_comp (fun a => signedCoefficient sd (e i) (e j) a * signedCoefficient sd a (e k) (e l)),
    e.sum_comp (fun a => signedCoefficient sd (e j) (e k) a * signedCoefficient sd (e i) a (e l))]
  exact signedCoefficient_assoc sd (e i) (e j) (e k) (e l)

theorem ordinaryTensor_associative (e : Fin 4 ≃ SimpleClass C) :
    Associative (ordinaryTensor e) := by
  intro i j k l
  dsimp only [ordinaryTensor]
  exact_mod_cast (categoryTable_laws ℂ e).assoc i j k l

/-- Equal signed and unsigned Casimir traces force a spherical pivot on an
actual category. The unsigned table may use a different numbering. -/
theorem spherical_of_equal_casimir_trace (sd : SelfDualSimples C) (e f : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (h : casimirTrace (signedTensor sd e) = casimirTrace (ordinaryTensor f)) :
    AdmitsSphericalStructure C := by
  classical
  let p := signedTensor sd e
  let n := ordinaryTensor e
  have ps : (Parameters.read p).tensor = p := read_signedTensor sd e hu
  have ns : (Parameters.read n).tensor = n := read_ordinaryTensor sd e hu
  have pa := signedTensor_associative sd e
  have na := ordinaryTensor_associative e
  have dom (i j k : Fin 4) : |p i j k| ≤ n i j k := (signedCoefficient_bounds sd (e i) (e j) (e k)).1
  have tr : (Parameters.read p).casimir.trace = (Parameters.read n).casimir.trace := by
    change casimirTrace (Parameters.read p).tensor = casimirTrace (Parameters.read n).tensor
    rw [ps,ns]
    exact h.trans (ordinary_trace_relabel f e)
  obtain ⟨s,_,hs,sign⟩ := Parameters.trace_rigidity (Parameters.read p) (Parameters.read n)
    (by rw [ps]; exact pa) (by rw [ns]; exact na) (by simpa only [ps,ns] using dom) tr
  apply spherical_of_resigned sd (fun i => decide (s (e.symm i) = -1))
  intro i j k
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  obtain ⟨k,rfl⟩ := e.surjective k
  have convertSign (a) : signInt (decide (s a = -1)) = s a := by rcases hs a with h | h <;> simp [signInt,h]
  simpa only [Equiv.symm_apply_apply, convertSign, ps, ns, p, n, signedTensor,
    ordinaryTensor, categoryTable] using (sign i j k).symm

/-- Every complex rank-four fusion category with self-dual simples and
multiplicity-free products is spherical. No Casimir equality is required. -/
theorem spherical_of_selfDual_multiplicityFree (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0 = fusionUnitClass ℂ) (hm : ∀ i j k, categoryTable ℂ e i j k ≤ 1) :
    AdmitsSphericalStructure C := by
  apply spherical_of_equal_casimir_trace sd e e hu
  rw [casimirTrace_eq_sum,casimirTrace_eq_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  let z := signedTensor sd e i j k
  let n := categoryTable ℂ e i j k
  have hb : |z| ≤ (n : ℤ) := (signedCoefficient_bounds sd (e i) (e j) (e k)).1
  have hc : z ≡ (n : ℤ) [ZMOD 2] := (signedCoefficient_bounds sd (e i) (e j) (e k)).2
  have hn : n ≤ 1 := hm i j k
  rw [abs_le] at hb
  rw [Int.modEq_iff_dvd] at hc
  change z^2 = (n : ℤ)^2
  have sat : z = n ∨ z = -(n : ℤ) := by omega
  rcases sat with h | h
  · rw [h]
  · rw [h, neg_sq]

/-- Corollary 2.7, stated using just a based-table isomorphism. Its unit and
the self-duality of the four actual simples follow from the multiplication table. -/
theorem spherical_of_multiplicityOne_table (e : Fin 4 ≃ SimpleClass C)
    (t : FusionTable 4) (ht : t.Laws 0 id) (hm : ∀ i j k, t i j k ≤ 1)
    (he : (categoryTable ℂ e).Isomorphic t) : AdmitsSphericalStructure C := by
  classical
  obtain ⟨s,hs⟩ := he
  let f := s.symm.trans e
  have same (a b c : Fin 4) : categoryTable ℂ f a b c = t a b c := by
    simpa only [f,categoryTable,Equiv.trans_apply,Equiv.apply_symm_apply] using hs (s.symm a) (s.symm b) (s.symm c)
  let u := f.symm (fusionUnitClass ℂ)
  have left := ht.leftUnit u 0
  have right := (categoryTable_laws ℂ f).rightUnit 0 0
  change categoryTable ℂ f 0 u 0 = _ at right
  rw [same,left] at right
  have zu : u = 0 := by by_contra h; simp [h] at right
  have hu : f 0 = fusionUnitClass ℂ := by rw [← zu]; exact f.apply_symm_apply _
  apply spherical_of_selfDual_multiplicityFree (e := f)
  · intro i
    obtain ⟨a,rfl⟩ := f.surjective i
    have h := fusionMultiplicity_unit ℂ (f a) (f a)
    rw [← hu] at h
    change (categoryTable ℂ f a a 0 : ℤ) = _ at h
    rw [same,ht.coeff_unit] at h
    have fixed : f a = fusionDualClass ℂ (f a) := by by_contra hn; simp [hn] at h
    let := simple_rightDual ℂ (f a).rep
    exact SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans fixed)
  · exact hu
  · intro i j k; rw [same]; exact hm i j k

/-- The six self-dual multiplicity-one rows of the rank-four catalogue. -/
def Model.selfDualMultiplicityOne : Finset Model :=
  {.kleinFour, .fibonacciTimesC2, .repD10, .adjointSU2Level6, .fibonacciSquared, .adjointSU2Level7}

/-- Every complex categorification of any of these six rows is spherical. -/
theorem Model.spherical_of_selfDualMultiplicityOne (m : Model) (hm : m ∈ Model.selfDualMultiplicityOne)
    (e : Fin 4 ≃ SimpleClass C) (h : (categoryTable ℂ e).Isomorphic m.table) : AdmitsSphericalStructure C := by
  have facts : ∀ m ∈ Model.selfDualMultiplicityOne, m.dual = id ∧ ∀ i j k, m.table i j k ≤ 1 := by decide
  obtain ⟨hd,hb⟩ := facts m hm
  exact spherical_of_multiplicityOne_table e _ (hd ▸ m.table_laws) hb h

end CatLib.RankFour
