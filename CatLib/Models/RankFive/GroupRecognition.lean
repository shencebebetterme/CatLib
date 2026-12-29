/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:11:30 +08:00
-/
module

public import CatLib.GroupTheory.SylowRecognition

/-! # Recognizing the groups of orders twenty-four and sixty

The conjugation action on Sylow threes, respectively Sylow twos,
recovers the symmetric group on four letters and the alternating
group on five letters.
-/

@[expose] public section
namespace CatLib.RankFive
open SmallClassEquation SylowRecognition Subgroup
open scoped Classical Pointwise
set_option maxHeartbeats 900000

variable {G : Type*} [Group G] [Finite G] (z : Subsingleton (center G))
    (five : Nat.card (ConjClasses G) = 5)

include z five in
theorem symmetric_four_of_centerless (order : Nat.card G = 24) :
    Nonempty (Equiv.Perm (Fin 4) ≃* G) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have size (P : Sylow 3 G) : Nat.card P = 3 := by
    rw [P.card_eq_multiplicity, order]
    decide +kernel
  have large := fun x : G => class24 order z five (x := x)
  have many : Nat.card (Sylow 3 G) = 4 := by
    obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := G)
    have idx : P.1.index = 8 := by
      have mul := P.1.index_mul_card
      rw [order, size] at mul
      omega
    have bounds := P.card_dvd_index
    rw [idx] at bounds
    have mod := card_sylow_modEq_one 3 G

    have ne : Nat.card (Sylow 3 G) ≠ 1 := by
      intro one
      let := (Nat.card_eq_one_iff_unique.mp one).1
      let := Sylow.normal_of_subsingleton P
      have nt : Nontrivial P := (P.1.nontrivial_iff_ne_bot).mpr
        ((P.1.one_lt_card_iff_ne_bot).mp (by rw [size]; decide))
      obtain ⟨x,nx⟩ := exists_ne (1 : P)
      have n : (x : G) ≠ 1 := fun h => nx (Subtype.ext h)
      have lt := class_lt_normal P.1 n x.property
      rw [size] at lt
      exact (large x n).not_gt lt
    have test : ∀ i : Fin 9, i.val ∣ 8 → i.val ≡ 1 [MOD 3] → i.val ≠ 1 → i.val = 4 := by decide
    exact test ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 8) bounds)⟩ bounds mod ne
  have uniq (P Q : Sylow 3 G) (x : G) (nx : x ≠ 1) (a : x ∈ P) (b : x ∈ Q) : P = Q := by
    have eq (R : Sylow 3 G) (h : x ∈ R) : zpowers x = R.1 := by
      have d := card_dvd_of_le (zpowers_le.mpr (show x ∈ R.1 from h))
      rw [size] at d
      have notone : Nat.card (zpowers x) ≠ 1 := by
        rw [Nat.card_zpowers]
        exact mt orderOf_eq_one_iff.mp nx
      exact eq_of_le_of_card_ge (zpowers_le.mpr h)
        ((size R).trans (((by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ d).resolve_left notone).symm).le
    exact Sylow.ext ((eq P a).symm.trans (eq Q b))



  obtain ⟨f,inj⟩ := faithful many (by decide) uniq large (by
    rw [order]
    have test : ∀ i : Fin 7, i.val ∣ 6 → 3 < i.val → 3 ∣ i.val := by decide
    exact fun d dv => test ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 6) dv)⟩ dv)
  exact ⟨(MulEquiv.ofBijective f ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨inj,by rw [order,Nat.card_perm,Nat.card_fin]; decide⟩)).symm⟩

private theorem two_size (order : Nat.card G = 60) (P : Sylow 2 G) :
    Nat.card P = 4 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  rw [P.card_eq_multiplicity, order]
  decide +kernel

include z five in
private theorem two_element (order : Nat.card G = 60) (P : Sylow 2 G)
    {x : G} (ne : x ≠ 1) (hx : x ∈ P) :
    P.1 = centralizer {x} ∧ (conjugatesOf x).ncard = 15 ∧
      ∀ y : G, (conjugatesOf y).ncard = 15 → IsConj x y := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  have size := two_size order P
  have comm := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (show Nat.card P = 2 ^ 2 from size)
  have le : P.1 ≤ centralizer {x} := by
    intro y hy
    exact mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (isMulCommutative_iff.mp comm (⟨y,hy⟩ : P) ⟨x,hx⟩))
  have prod := P.1.index_mul_card
  rw [size,order] at prod
  have dv : (conjugatesOf x).ncard ∣ 15 := by
    rw [← index_centralizer_eq_ncard, ← show P.1.index = 15 from by omega]
    exact index_dvd_of_le le
  have c := (class60 order z five ne).2 dv
  have cen := (centralizer {x}).index_mul_card
  rw [index_centralizer_eq_ncard,c.1,order] at cen
  exact ⟨eq_of_le_of_card_ge le (by omega),c⟩

include z five in
private theorem two_action (order : Nat.card G = 60) :
    Nat.card (Sylow 2 G) = 5 ∧
      ∀ P Q : Sylow 2 G, ∀ x : G, x ≠ 1 → x ∈ P → x ∈ Q → P = Q := by
  have uniq (P Q : Sylow 2 G) (x : G) (ne : x ≠ 1) (hx : x ∈ P) (hy : x ∈ Q) : P = Q :=
    Sylow.ext ((two_element z five order P ne hx).1.trans
      (two_element z five order Q ne hy).1.symm)
  refine ⟨?_,uniq⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
  have nt : Nontrivial P := (P.1.nontrivial_iff_ne_bot).mpr
    ((P.1.one_lt_card_iff_ne_bot).mp (by rw [two_size order]; decide))
  obtain ⟨x,nx⟩ := exists_ne (1 : P)
  have n : (x : G) ≠ 1 := fun h => nx (Subtype.ext h)
  have cx := two_element z five order P n x.property
  let S := Σ Q : Sylow 2 G, {y : Q // y ≠ 1}
  let f : S → conjugatesOf (x : G) := fun ⟨Q,y,ny⟩ =>
    ⟨y,cx.2.2 y (two_element z five order Q
      (fun h => ny (Subtype.ext h)) y.property).2.1⟩

  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨Q,y,ny⟩ ⟨R,z,nz⟩ h
      have eq : (y : G) = (z : G) := congrArg Subtype.val h
      have e := uniq Q R y (fun h => ny (Subtype.ext h)) y.property (eq ▸ z.property)
      subst R
      have e : y = z := Subtype.ext eq
      subst z
      rfl
    · rintro ⟨y,hy⟩
      obtain ⟨g,rfl⟩ := isConj_iff.mp hy
      have h : g * (x : G) * g⁻¹ ∈ (g • P).1 := by
        exact smul_mem_pointwise_smul _ (MulAut.conj g) P.1 x.property
      refine ⟨⟨g • P,⟨_,h⟩,?_⟩,rfl⟩
      intro e
      exact n (isConj_one_left.mp (isConj_iff.mpr ⟨g,congrArg Subtype.val e⟩))
  have card := Nat.card_congr (Equiv.ofBijective f bij)
  let := Fintype.ofFinite (Sylow 2 G)
  have part (Q : Sylow 2 G) : Nat.card {y : Q // y ≠ 1} = 3 := by
    let := Fintype.ofFinite Q
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun y : Q => y = 1),
      Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card]
    change Nat.card Q.1 - 1 = 3
    rw [two_size order]
  change Nat.card (Σ Q : Sylow 2 G, {y : Q // y ≠ 1}) = _ at card
  rw [Nat.card_sigma,Nat.card_coe_set_eq,cx.2.1] at card
  simp only [part,Finset.sum_const,Finset.card_univ,smul_eq_mul,
    ← Nat.card_eq_fintype_card] at card
  omega

include z five in
theorem alternating_five_of_centerless (order : Nat.card G = 60) :
    Nonempty (alternatingGroup (Fin 5) ≃* G) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨many,uniq⟩ := two_action z five order
  have large := fun x : G => fun h : x ≠ 1 => (class60 order z five h).1
  obtain ⟨f,inj⟩ := faithful many (by decide) uniq large (by
    rw [order]
    have test : ∀ i : Fin 13, i.val ∣ 12 → 4 < i.val → 2 ∣ i.val := by decide
    exact fun d dv => test ⟨d,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide : 0 < 12) dv)⟩ dv)
  let E := MonoidHom.ofInjective inj
  have idx := f.range.index_mul_card
  rw [← Nat.card_congr E.toEquiv, order, Nat.card_perm, Nat.card_fin,
    show Nat.factorial 5 = 120 by decide] at idx
  have eq : f.range = alternatingGroup (Fin 5) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two (by omega)
  exact ⟨(E.trans (MulEquiv.subgroupCongr eq)).symm⟩

end CatLib.RankFive
