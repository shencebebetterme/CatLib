/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:18:33 +08:00
-/
module

public import CatLib.GroupTheory.AlternatingH2
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Detecting scalar multipliers on subgroups of coprime index -/

@[expose] public section
noncomputable section
namespace CatLib.ScalarCocycle
open scoped Classical IsMulCommutative
set_option backward.isDefEq.respectTransparency false
universe u
variable {G A : Type u} [Group G] [CommGroup A]

/-- The factor for the monomial representation induced from a projective character. -/
theorem monomial (j : scalarCocycles G A) (H : Subgroup G) (s : H → A)
    (hs : ∀ a b : H, j.val a b * s (a*b) = s a * s b) :
    ∃ f : G → G ⧸ H → A, ∀ a b x, j.val a b * f (a*b) x = f a (b • x) * f b x := by
  let t (x : G ⧸ H) := x.out
  have rep (x : G ⧸ H) : (↑(t x) : G ⧸ H) = x := QuotientGroup.out_eq' x
  let h (a : G) (x : G ⧸ H) : H := ⟨(t (a • x))⁻¹ * (a * t x), by
    apply QuotientGroup.eq.mp
    rw [rep]
    exact congrArg (a • ·) (rep x).symm⟩
  have e (a : G) (x) : t (a • x) * h a x = a * t x := mul_inv_cancel_left _ _
  have c (a b : G) (x) : h (a*b) x = h a (b • x) * h b x := by
    apply Subtype.ext
    apply mul_left_cancel (a := t ((a*b) • x))
    rw [e,mul_smul,Subgroup.coe_mul,← mul_assoc,e,mul_assoc,mul_assoc,e]
  refine ⟨fun a x => j.val a (t x) * s (h a x) / j.val (t (a • x)) (h a x),?_⟩
  intro a b x
  have l (u v w : G) : j.val (u*v) w * j.val u v = j.val v w * j.val u (v*w) := law j u v w
  have r := l a (t (b • x)) (h b x)
  rw [e] at r
  have q := l (t (a • b • x)) (h a (b • x)) (h b x)
  rw [e] at q
  dsimp only
  rw [c,mul_smul,Subgroup.coe_mul,← mul_div_assoc,div_mul_div_comm,div_eq_div_iff_mul_eq_mul]
  calc
    _ = (j.val (a*b) (t x) * j.val a b) * j.val (t (b • x)) (h b x) *
        j.val (t (a • b • x)) (h a (b • x)) * s (h a (b • x) * h b x) := by ac_rfl
    _ = j.val b (t x) * (j.val (a * t (b • x)) (h b x) * j.val a (t (b • x))) *
        j.val (t (a • b • x)) (h a (b • x)) * s (h a (b • x) * h b x) := by
      rw [l,r]; ac_rfl
    _ = j.val b (t x) * j.val a (t (b • x)) *
        (j.val (h a (b • x)) (h b x) * j.val (t (a • b • x)) ((h a (b • x)).val * (h b x).val)) *
          s (h a (b • x) * h b x) := by rw [← q]; ac_rfl
    _ = _ := by
      rw [mul_comm (j.val (h a (b • x)) (h b x)),mul_assoc _ (j.val _ _ * _),
        mul_assoc _ (j.val (h a (b • x)) (h b x)),hs]
      ac_rfl

theorem pow_index [Finite G] (j : scalarCocycles G A) (H : Subgroup G) (s : H → A)
    (hs : ∀ a b : H, j.val a b * s (a*b) = s a * s b) :
    classes G A j ^ H.index = 1 := by
  obtain ⟨f,h⟩ := monomial j H s hs
  let := Fintype.ofFinite (G ⧸ H)
  rw [← map_pow,classes_one_iff]
  refine ⟨fun a => ∏ x, f a x, fun a b => ?_⟩
  change (j.val a b) ^ H.index * _ = _
  rw [Subgroup.index,Nat.card_eq_fintype_card,← Finset.card_univ,← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * ∏ x, f b x) (Equiv.prod_comp (MulAction.toPerm b) (f a))

variable [RootableBy A ℕ]

theorem cyclic [IsCyclic G] : Subsingleton (ScalarH2 G A) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨j,rfl⟩ := classes_surjective x
  obtain ⟨l,rfl⟩ := classes_surjective y
  rw [← pairing_eq_iff]
  suffices ∀ p : alternatingPairs G A, p = 1 from (this _).trans (this _).symm
  intro p
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  ext a b
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  simp [map_zpow,p.property g]

theorem cyclic_index [Finite G] (H : Subgroup G) [IsCyclic H] (x : ScalarH2 G A) :
    x ^ H.index = 1 := by
  obtain ⟨j,rfl⟩ := classes_surjective x
  let r : scalarCocycles H A := ⟨fun a b => j.val a b,fun a b c => law j a.val b.val c.val⟩
  obtain ⟨s,h⟩ := (classes_one_iff r).mp ((cyclic (G := H) (A := A)).allEq _ _)
  exact pow_index j H s h

theorem coprime_indices [Finite G] (H K : Subgroup G) [IsCyclic H] [IsCyclic K]
    (cop : H.index.Coprime K.index) : Subsingleton (ScalarH2 G A) := by
  have t (x : ScalarH2 G A) : x = 1 := by
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one (cyclic_index H x))
      (orderOf_dvd_of_pow_eq_one (cyclic_index K x))
  exact ⟨fun x y => (t x).trans (t y).symm⟩

end CatLib.ScalarCocycle