/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.NormalForm
public import CatLib.Models.RankFour.Pointed
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.FusionCategory.Pointed.Spherical
public import CatLib.FusionCategory.PointedCriterion
public import CatLib.FusionRing.Table.NearGroup

/-! # Rank-four invertible simples

An invertible member of the dual pair forces either the cyclic pointed ring
or the near-group rules over C₃. If the self-dual nonunit is invertible, its
action exchanges the dual pair, giving the family S(m). For a pointed
category the two allowed tables are the group rings of C₄ and C₂ × C₂.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib
namespace CatLib.RankFour

/-- The C₃ near-group rule in the ordering (1,ρ,g,g²). -/
abbrev nearGroupC3 (m : ℕ) : FusionTable 4 := dualPairTable m 1 0 0 0 1

/-- The involution family S(m) in the ordering (1,g,x,x*). -/
abbrev involutionFamily (m : ℕ) : FusionTable 4 := dualPairTable 0 0 0 1 m m

private theorem squares_one (a b : ℕ) (h : a*a+b*b=1) :
    (a=1 ∧ b=0) ∨ (a=0 ∧ b=1) := by
  have ha := Nat.le_mul_self a
  have hb := Nat.le_mul_self b
  have : a ≤ 1 := by omega
  have : b ≤ 1 := by omega
  interval_cases a <;> interval_cases b <;> norm_num at *

private theorem squares_not_two_apart (a b : ℕ) (h : a*a = b*b+2) : False := by
  by_cases hab : a ≤ b
  · have le := Nat.mul_le_mul hab hab
    omega
  have hba : b+1 ≤ a := by omega
  have le := Nat.mul_le_mul hba hba
  have bz : b = 0 := by nlinarith
  subst b
  have ha := Nat.le_mul_self a
  have : a ≤ 2 := by omega
  interval_cases a <;> norm_num at *

variable {a b c d e f : ℕ}

private theorem invertible_pair_parameters
    (laws : FusionTable.Laws (dualPairTable a b c d e f) 0 pairDual)
    (inv : FusionTable.InvertibleLabel (dualPairTable a b c d e f) 0 pairDual 2) :
    (a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∧ e=0 ∧ f=0) ∨
    (b=1 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=1) := by
  have hc : c=0 := inv 1
  have he : e=0 := inv 2
  subst c e
  have r := laws.assoc 1 1 2 2
  have s := laws.assoc 1 1 2 3
  have t := laws.assoc 2 2 3 2
  norm_num [dualPairTable, Fin.sum_univ_four, Matrix.cons_val] at r s t
  rcases squares_one b d (by nlinarith [r]) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · right
    have hf : f = 1 := by nlinarith [Nat.le_mul_self f]
    simp [hf]
  · left
    simp at s t
    exact ⟨s, rfl, rfl, rfl, rfl, t⟩

private theorem invertible_self_parameters
    (laws : FusionTable.Laws (dualPairTable a b c d e f) 0 pairDual)
    (inv : FusionTable.InvertibleLabel (dualPairTable a b c d e f) 0 pairDual 1) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=1 ∧ e=f := by
  have ha : a=0 := inv 1
  have hb : b=0 := inv 2
  subst a b
  have r := laws.assoc 1 1 2 2
  have s := laws.assoc 1 2 2 2
  have t := laws.assoc 2 2 3 2
  norm_num [dualPairTable, Fin.sum_univ_four, Matrix.cons_val] at r s t
  rcases squares_one c d (by nlinarith [r]) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (squares_not_two_apart f e (by nlinarith [t])).elim
  · exact ⟨rfl, rfl, rfl, rfl, by simpa using s⟩

/-- If a member of the dual pair is invertible, the ordinary table is
cyclic pointed or has C₃ near-group rules. -/
theorem dualPair_invertible_pair (t : FusionTable 4) (h : t.Laws 0 pairDual)
    (hi : t.InvertibleLabel 0 pairDual 2) :
    t = Model.cyclicFour.table ∨ t = nearGroupC3 (t 1 1 1) := by
  obtain ⟨a,b,c,d,e,f,ht⟩ : ∃ a b c d e f, t = dualPairTable a b c d e f :=
    ⟨_,_,_,_,_,_,dualPair_normal_form t h⟩
  rw [ht] at h hi ⊢
  rcases invertible_pair_parameters h hi with ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- An invertible self-dual nonunit exchanges the other two nonunit
simples. Their common coefficient determines the entire table. -/
theorem dualPair_invertible_self (t : FusionTable 4) (h : t.Laws 0 pairDual)
    (hi : t.InvertibleLabel 0 pairDual 1) : t = involutionFamily (t 2 2 2) := by
  obtain ⟨a,b,c,d,e,f,ht⟩ : ∃ a b c d e f, t = dualPairTable a b c d e f :=
    ⟨_,_,_,_,_,_,dualPair_normal_form t h⟩
  rw [ht] at h hi ⊢
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := invertible_self_parameters h hi
  rfl

/-- A self-dual pointed table has the Klein group multiplication in any
numbering with the unit first. -/
theorem selfDual_pointed_table (t : FusionTable 4) (h : t.Laws 0 id)
    (hi : ∀ i, t.InvertibleLabel 0 id i) : t = Model.kleinFour.table := by
  obtain ⟨a,b,c,d,e,f,g,l,s,z,ht⟩ : ∃ a b c d e f g l s z, t = selfDualTable a b c d e f g l s z :=
    ⟨_,_,_,_,_,_,_,_,_,_,selfDual_normal_form t h⟩
  rw [ht] at h hi ⊢
  have ha : a=0 := hi 1 1
  have hb : b=0 := hi 1 2
  have hc : c=0 := hi 1 3
  have hd : d=0 := hi 2 1
  have hg : g=0 := hi 2 2
  have hl : l=0 := hi 2 3
  have hf : f=0 := hi 3 1
  have hs : s=0 := hi 3 2
  have hz : z=0 := hi 3 3
  subst a b c d g l f s z
  have r := h.assoc 1 1 2 2
  norm_num [selfDualTable, Fin.sum_univ_four, Matrix.cons_val] at r
  have he : e=1 := by nlinarith [Nat.le_mul_self e]
  subst e
  rfl

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
/-- Tensoring a simple and its dual gives exactly the unit row when the
simple is tensor invertible. -/
theorem invertibleLabel_of_tensorInvertible {n : ℕ} (e : Fin n ≃ SimpleClass C)
    {u : Fin n} {d : Fin n → Fin n} (h : (categoryTable ℂ e).Laws u d)
    (i : Fin n) (hi : IsTensorInvertible (e i).rep) : (categoryTable ℂ e).InvertibleLabel u d i := by
  classical
  let := hi.isEquivalence_tensorLeft
  let W := (e i).rep ⊗ (e (d i)).rep
  let : Simple W := simple_obj (tensorLeft (e i).rep) (e (d i)).rep
  let j := e.symm (SimpleClass.of W)
  let θ : W ≅ (e j).rep := (SimpleClass.repOfIso W).symm ≪≫
    eqToIso (congrArg SimpleClass.rep (e.apply_symm_apply _).symm)
  have row (k : Fin n) : categoryTable ℂ e i (d i) k = if k=j then 1 else 0 := by
    refine (Linear.homCongr ℂ (Iso.refl (e k).rep) θ).finrank_eq.trans ?_
    simp [simpleClass_hom_finrank]
  have hj : u=j := by
    by_contra hn
    have hu := row u
    rw [h.coeff_unit] at hu
    simp [hn] at hu
  simpa [FusionTable.InvertibleLabel, hj] using row

/-- In a rank-four category with a non-self-dual simple, a nontrivial
invertible simple forces one of the two one-parameter ring presentations. -/
theorem category_dualPair_with_invertible (hrank : Fintype.card (SimpleClass C) = 4)
    (nonself : ∃ i : SimpleClass C, fusionDualClass ℂ i ≠ i)
    (nontrivial : ∃ i : SimpleClass C, i ≠ fusionUnitClass ℂ ∧ IsTensorInvertible i.rep) :
    ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧
      ((∃ m, categoryTable ℂ e = nearGroupC3 m) ∨ (∃ m, categoryTable ℂ e = involutionFamily m)) := by
  obtain ⟨e,hu,hd | hd⟩ := category_number_duality ℂ hrank
  · obtain ⟨i, hi⟩ := nonself
    obtain ⟨j, rfl⟩ := e.surjective i
    exact (hi (hd j)).elim
  let t := categoryTable ℂ e
  have laws : t.Laws 0 pairDual := by simpa [t, ← hu, hd] using categoryTable_laws ℂ e
  have commute : t 2 3 = t 3 2 := by
    rw [dualPair_normal_form t laws]
    rfl
  obtain ⟨i,hi,inv⟩ := nontrivial
  obtain ⟨j,rfl⟩ := e.surjective i
  have row := invertibleLabel_of_tensorInvertible e laws j inv
  refine ⟨e,hu,?_⟩
  have paired (h : t.InvertibleLabel 0 pairDual 2) :
      (∃ m, t = nearGroupC3 m) ∨ (∃ m, t = involutionFamily m) := by
    rcases dualPair_invertible_pair t laws h with c | ng
    · exact Or.inr ⟨0,c⟩
    · exact Or.inl ⟨_,ng⟩
  fin_cases j
  · exact (hi hu).elim
  · exact Or.inr ⟨_,dualPair_invertible_self t laws row⟩
  · exact paired row
  · apply paired
    intro k
    change t 2 3 k = _
    rw [commute]
    exact row k

/-- Pointed rank-four fusion categories have exactly the Klein or cyclic
table. Both tables have actual complex pointed realizations. -/
theorem category_pointed_iff (hrank : Fintype.card (SimpleClass C) = 4) :
    IsPointedTensorCategory (C := C) ↔ ∃ e : Fin 4 ≃ SimpleClass C, e 0 = fusionUnitClass ℂ ∧
      (categoryTable ℂ e = Model.kleinFour.table ∨ categoryTable ℂ e = Model.cyclicFour.table) := by
  constructor
  · intro pointed
    obtain ⟨e,hu,hd | hd⟩ := category_number_duality ℂ hrank
    · have laws : (categoryTable ℂ e).Laws 0 id := by
        simpa [← hu, hd, Function.id_def] using categoryTable_laws ℂ e
      exact ⟨e,hu,Or.inl (selfDual_pointed_table _ laws
        (fun i => invertibleLabel_of_tensorInvertible e laws i (pointed _ inferInstance)))⟩
    · let t := categoryTable ℂ e
      have laws : t.Laws 0 pairDual := by simpa [t, ← hu, hd] using categoryTable_laws ℂ e
      have inv (i : Fin 4) : t.InvertibleLabel 0 pairDual i :=
        invertibleLabel_of_tensorInvertible e laws i (pointed _ inferInstance)
      refine ⟨e,hu, Or.inr ?_⟩
      rcases dualPair_invertible_pair t laws (inv 2) with cyclic | ng
      · exact cyclic
      · have x : t 1 1 2 = 0 := inv 1 2
        rw [ng] at x
        contradiction
  · rintro ⟨e,hu,ht | ht⟩
    · apply pointed_of_table_inverses e hu id
      all_goals rw [ht]; decide
    · apply pointed_of_table_inverses e hu pairDual
      all_goals rw [ht]; decide

/-- Every categorification of either pointed ring has a spherical pivot
with all simple dimensions one. -/
theorem pointed_tables_spherical (hrank : Fintype.card (SimpleClass C) = 4)
    (e : Fin 4 ≃ SimpleClass C) (hu : e 0 = fusionUnitClass ℂ)
    (ht : categoryTable ℂ e = Model.kleinFour.table ∨ categoryTable ℂ e = Model.cyclicFour.table) :
    ∃ p : PivotalStructure C, p.IsSpherical ∧ ∀ (X : C) [Simple X], FusionCenter.pivotalDimension ℂ p X = 1 :=
  CatLib.pointed_spherical ((category_pointed_iff hrank).mpr ⟨e,hu,ht⟩)

end CatLib.RankFour
