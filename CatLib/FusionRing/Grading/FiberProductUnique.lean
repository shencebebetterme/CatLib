/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:56:56 +08:00
-/
module

public import CatLib.FusionRing.Grading.FiberProduct

/-! # Uniqueness in Goursat's lemma for based rings -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {ι κ A B : Type*} [Ring A] [Ring B] {R : BasedRingData ι A} {S : BasedRingData κ B}
namespace Subgrading
variable {G H : Type*} [Group G] [Group H]
  (d : Subgrading R G) (f : Subgrading S G) (d' : Subgrading R H) (f' : Subgrading S H)

/-- Nikshych, Definition 2.1. A simultaneous change of grading group
identifies the same two projected supports with the same homogeneous parts. -/
def SameData : Prop :=
  d.carrier = d'.carrier ∧ f.carrier = f'.carrier ∧
    ∃ e : G ≃* H,
      (∀ (i : d.carrier) (j : d'.carrier), i.val = j.val → e (d.degree i) = d'.degree j) ∧
      (∀ (i : f.carrier) (j : f'.carrier), i.val = j.val → e (f.degree i) = f'.degree j)

theorem matched (i : d.carrier) (j : f.carrier) :
    (d.fiberProduct f).rel i.val j.val ↔ d.degree i = f.degree j :=
  ⟨fun ⟨_,_,e⟩ => e,fun e => ⟨i.property,j.property,e⟩⟩

/-- Equality of fiber products detects exactly the allowed relabellings. -/
theorem fiberProduct_eq_iff : d.fiberProduct f = d'.fiberProduct f' ↔ d.SameData f d' f' := by
  constructor
  · intro eq
    have l : d.carrier = d'.carrier := by rw [← d.fiberProduct_left f,eq,fiberProduct_left]
    have r : f.carrier = f'.carrier := by rw [← d.fiberProduct_right f,eq,fiberProduct_right]
    let L : d.carrier ≃ d'.carrier := Equiv.subtypeEquivRight (fun i => show i ∈ d.carrier ↔ i ∈ d'.carrier by rw [l])
    let M : f.carrier ≃ f'.carrier := Equiv.subtypeEquivRight (fun i => show i ∈ f.carrier ↔ i ∈ f'.carrier by rw [r])
    have rel (i : d.carrier) (j : f.carrier) :
        d.degree i = f.degree j ↔ d'.degree (L i) = f'.degree (M j) := by
      rw [← matched,← matched,eq]
      rfl
    let pick (g : G) := (d.surj g).choose
    have spec (g : G) : d.degree (pick g) = g := (d.surj g).choose_spec
    let e (g : G) := d'.degree (L (pick g))
    have right (j : f.carrier) : e (f.degree j) = f'.degree (M j) :=
      (rel _ j).mp (spec _)
    have left (i : d.carrier) : e (d.degree i) = d'.degree (L i) := by
      obtain ⟨j,hj⟩ := f.surj (d.degree i)
      rw [← hj,right]
      exact ((rel i j).mp hj.symm).symm
    have bij : Function.Bijective e := by
      constructor
      · intro g h
        obtain ⟨i,rfl⟩ := d.surj g
        obtain ⟨j,rfl⟩ := f.surj h
        rw [left,right]
        exact (rel i j).mpr
      intro h
      obtain ⟨i,rfl⟩ := d'.surj h
      obtain ⟨i,rfl⟩ := L.surjective i
      exact ⟨_,left i⟩
    have mul (g h : G) : e (g*h) = e g * e h := by
      obtain ⟨i,rfl⟩ := d.surj g
      obtain ⟨j,rfl⟩ := d.surj h
      obtain ⟨t,ht⟩ := R.exists_product_index d.unital i.val j.val
      let x : d.carrier := ⟨t,d.closed.mul i.property j.property ht⟩
      rw [← d.mul (i := i) (j := j) (x := x) ht,left,left,left]
      exact d'.mul ht
    refine ⟨l,r,⟨Equiv.ofBijective e bij,mul⟩,?_,?_⟩
    · intro i j h
      rw [← (Subtype.ext h : L i = j)]
      exact left i
    intro i j h
    rw [← (Subtype.ext h : M i = j)]
    exact right i
  rintro ⟨l,r,e,a,b⟩
  apply PairSupport.ext
  intro i j
  constructor
  · rintro ⟨x,y,h⟩
    have x' : i ∈ d'.carrier := l ▸ x
    have y' : j ∈ f'.carrier := r ▸ y
    exact ⟨x',y',(a ⟨i,x⟩ ⟨i,x'⟩ rfl).symm.trans ((congrArg e h).trans (b ⟨j,y⟩ ⟨j,y'⟩ rfl))⟩
  rintro ⟨x,y,h⟩
  have x' : i ∈ d.carrier := l.symm ▸ x
  have y' : j ∈ f.carrier := r.symm ▸ y
  exact ⟨x',y',e.injective ((a ⟨i,x'⟩ ⟨i,x⟩ rfl).trans (h.trans (b ⟨j,y'⟩ ⟨j,y⟩ rfl).symm))⟩

end Subgrading
end CatLib
