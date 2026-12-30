/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:38:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PointClasses
public import CatLib.FusionCategory.Frobenius.QuotientTests
public import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Detecting a finite quotient using point classes

A proper subgroup of a finite group misses a conjugacy class. Thus a
curve maps onto a prescribed finite quotient once it passes through a
finite set of points. The points may be chosen over extensions of
distinct, arbitrarily large degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open MulAction Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G F A : Type} [Group G] [Group F] [Finite F] [Group A]

/-- If every element has a fixed point on a transitive finite set,
the set has just one element. -/
theorem one_coset (X : Type) [Finite X] [Nonempty X] [MulAction F X]
    [IsPretransitive F X] (h : ∀ g : F, (fixedBy X g).Nonempty) :
    Subsingleton X := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite F
  have u : Subsingleton (orbitRel.Quotient F X) :=
    (pretransitive_iff_subsingleton_quotient F X).mp inferInstance
  let := Fintype.ofFinite (Quotient (orbitRel F X))
  have k : Fintype.card (Quotient (orbitRel F X)) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ (Classical.arbitrary X),fun _ => Subsingleton.elim _ _⟩
  have e := sum_card_fixedBy_eq_card_orbits_mul_card_group F X
  rw [k,one_mul] at e
  have a : Fintype.card (fixedBy X (1 : F)) ≤ 1 := by
    by_contra! ne
    have big : (∑ _ : F, (1 : ℕ)) < ∑ g : F, Fintype.card (fixedBy X g) := by
      apply Finset.sum_lt_sum _ ⟨1,Finset.mem_univ _,ne⟩
      intro g _
      have : Nonempty (fixedBy X g) := (h g).to_subtype
      exact Fintype.card_pos
    rw [e] at big
    simp at big
  have le : Fintype.card X ≤ Fintype.card (fixedBy X (1 : F)) :=
    Fintype.card_le_of_injective (fun x => ⟨x,one_smul F x⟩)
      (fun _ _ e => congrArg Subtype.val e)
  exact ⟨Fintype.card_le_one_iff.mp (le.trans a)⟩

theorem onto_of_classes (f : G →* F) (h : ∀ t, ∃ x, IsConj (f x) t) :
    Function.Surjective f := by
  have u : Subsingleton (F ⧸ f.range) := by
    apply one_coset (F := F)
    intro t
    obtain ⟨x,hx⟩ := h t
    obtain ⟨a,rfl⟩ := isConj_iff.mp hx
    refine ⟨↑a,?_⟩
    rw [mem_fixedBy, MulAction.Quotient.smul_coe,eq_comm,QuotientGroup.eq]
    simp only [smul_eq_mul,mul_assoc,inv_mul_cancel,mul_one,inv_mul_cancel_left]
    exact ⟨x,rfl⟩
  intro t
  have m : (1 : F)⁻¹*t ∈ f.range :=
    QuotientGroup.eq.mp (Subsingleton.elim (α := F ⧸ f.range) _ _)
  simpa using m

namespace PointClasses
variable [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
  {L : PointClasses A} (dense : Dense L.forward) (N : OpenNormalSubgroup A)

include dense in
theorem high_class (t : A ⧸ N.toSubgroup) (n : ℕ) :
    ∃ d ≥ n, ∃ w ∈ L.points d, IsConj (QuotientGroup.mk' N.toSubgroup w) t := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N.toSubgroup t
  obtain ⟨x,hx,m⟩ := dense.exists_mem_open
    (N.isOpen.preimage (continuous_const (y := a⁻¹) |>.mul continuous_id))
    ⟨a,by simp⟩
  obtain ⟨d,hd,w,hw,y,h,eq⟩ := L.high x hx N n
  let f := QuotientGroup.mk' N.toSubgroup
  have e : f a = f y := (QuotientGroup.eq.mpr m).trans (QuotientGroup.eq.mpr eq)
  refine ⟨d,hd,w,hw,?_⟩
  change IsConj (f w) (f a)
  rw [e]
  exact f.map_isConj h

include dense in
/-- Extend the specified point by points in distinct degrees representing
every class in the finite quotient. -/
theorem test_degrees {b : ℕ} (hb : 0 < b) {z : A} (hz : z ∈ L.points b)
    (T : Finset (A ⧸ N.toSubgroup)) :
    ∃ (S : Finset ℕ) (w : ℕ → A), b ∈ S ∧ w b = z ∧
      (∀ n ∈ S, 0 < n ∧ w n ∈ L.points n) ∧
      ∀ t ∈ T, ∃ d ∈ S, IsConj (QuotientGroup.mk' N.toSubgroup (w d)) t := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨{b},fun _ => z,by simp,rfl,?_,by simp⟩
    intro n hn
    obtain rfl := Finset.mem_singleton.mp hn
    exact ⟨hb,hz⟩
  | @insert a T _ ih =>
    obtain ⟨S,w,mem,eq,u,v⟩ := ih
    obtain ⟨d,hd,x,hx,c⟩ := high_class dense N a (S.sup id + 1)
    have ne (i) (hi : i ∈ S) : i ≠ d :=
      (lt_of_le_of_lt (Finset.le_sup (f := id) hi) (show S.sup id < d from hd)).ne
    let f := Function.update w d x
    have old (i) (hi : i ∈ S) : f i = w i := Function.update_of_ne (ne i hi) _ _
    have new : f d = x := Function.update_self _ _ _
    refine ⟨insert d S,f,Finset.mem_insert_of_mem mem,(old b mem).trans eq,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|m
      · rw [new]
        exact ⟨by omega,hx⟩
      rw [old i m]
      exact u i m
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|m
    · exact ⟨d,Finset.mem_insert_self _ _,by rwa [new]⟩
    obtain ⟨i,hi,z⟩ := v t m
    exact ⟨i,Finset.mem_insert_of_mem hi,by rwa [old i hi]⟩

include dense in
theorem force_quotient {b : ℕ} (hb : 0 < b) {z : A} (hz : z ∈ L.points b) :
    ∃ (S : Finset ℕ) (w : ℕ → A), b ∈ S ∧ w b = z ∧
      (∀ n ∈ S, 0 < n ∧ w n ∈ L.points n) ∧
      ∀ {G : Type} [Group G] (f : G →* A),
        (∀ n ∈ S, ∃ g, IsConj (f g) (w n)) → FullMod N f := by
  classical
  let := Fintype.ofFinite (A ⧸ N.toSubgroup)
  obtain ⟨S,w,m,e,u,v⟩ := test_degrees dense N hb hz Finset.univ
  refine ⟨S,w,m,e,u,?_⟩
  intro G _ f h
  let π := QuotientGroup.mk' N.toSubgroup
  have onto : Function.Surjective (π.comp f) := by
    apply onto_of_classes
    intro t
    obtain ⟨d,hd,c⟩ := v t (Finset.mem_univ _)
    obtain ⟨g,hg⟩ := h d hd
    exact ⟨g,(π.map_isConj hg).trans c⟩
  intro x
  obtain ⟨g,hg⟩ := onto (π x)
  exact ⟨g,QuotientGroup.eq.mp hg.symm⟩

end PointClasses

end CatLib.Frobenius.External.Companion
