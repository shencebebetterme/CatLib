/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:56:04 +08:00
-/
module

public import CatLib.FusionRing.Grading.BlockGroup
public import CatLib.FusionRing.Grading.Subgroups

/-! # Common faithful gradings and their fiber product -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
variable {ι κ A B : Type*} [Ring A] [Ring B] {R : BasedRingData ι A} {S : BasedRingData κ B}
variable {G : Type*} [Group G]

/-- A faithful grading of a closed set of labels in a unital based ring. -/
structure Subgrading (R : BasedRingData ι A) (G : Type*) [Group G] where
  unital : R.IsUnital
  carrier : Set ι
  closed : R.IsClosedSupport carrier
  degree : carrier → G
  surj : Function.Surjective degree
  mul : ∀ {i j x : carrier}, R.Occurs i.val j.val x.val → degree x = degree i * degree j

namespace Subgrading
variable (d : Subgrading R G)

theorem mem_unit {u : ι} (e : R.basis u = 1) : u ∈ d.carrier :=
  d.closed.unit (by rw [← e]; simp)

theorem unit {u : ι} (e : R.basis u = 1) :
    d.degree ⟨u,d.mem_unit e⟩ = 1 := by
  let a : d.carrier := ⟨u,d.mem_unit e⟩
  have h := d.mul (i := a) (j := a) (x := a) ((R.occurs_unit_left e _ _).mpr rfl)
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem dual (i : d.carrier) :
    d.degree ⟨R.dual i.val,d.closed.dual i.property⟩ = (d.degree i)⁻¹ := by
  obtain ⟨u,e⟩ := d.unital
  apply eq_inv_of_mul_eq_one_right
  rw [← d.mul (x := ⟨u,d.mem_unit e⟩) ((R.coeff_dual_unit e i.val).trans_ne one_ne_zero)]
  exact d.unit e

/-- The matching pairs form a closed support. -/
def fiberProduct (f : Subgrading S G) : PairSupport R S where
  rel i j := ∃ (a : i ∈ d.carrier) (b : j ∈ f.carrier), d.degree ⟨i,a⟩ = f.degree ⟨j,b⟩
  unit := by
    obtain ⟨u,e⟩ := d.unital
    obtain ⟨v,h⟩ := f.unital
    exact ⟨u,v,e,h,d.mem_unit e,f.mem_unit h,(d.unit e).trans (f.unit h).symm⟩
  dual := by
    rintro i j ⟨a,b,h⟩
    exact ⟨d.closed.dual a,f.closed.dual b,(d.dual ⟨i,a⟩).trans
      ((congrArg Inv.inv h).trans (f.dual ⟨j,b⟩).symm)⟩
  mul := by
    rintro i j i' j' x y ⟨a,b,h⟩ ⟨c,l,q⟩ m n
    refine ⟨d.closed.mul a c m,f.closed.mul b l n,?_⟩
    rw [d.mul (i := ⟨i,a⟩) (j := ⟨i',c⟩) m,f.mul (i := ⟨j,b⟩) (j := ⟨j',l⟩) n,h,q]

theorem fiberProduct_left (f : Subgrading S G) : (d.fiberProduct f).left = d.carrier := by
  ext i
  constructor
  · rintro ⟨_,a,_⟩; exact a
  intro a
  obtain ⟨j,e⟩ := f.surj (d.degree ⟨i,a⟩)
  exact ⟨j.val,a,j.property,e.symm⟩

theorem fiberProduct_right (f : Subgrading S G) : (d.fiberProduct f).right = f.carrier := by
  ext j
  constructor
  · rintro ⟨_,_,b,_⟩; exact b
  intro b
  obtain ⟨i,e⟩ := d.surj (f.degree ⟨j,b⟩)
  exact ⟨i.val,i.property,b,e⟩

end Subgrading

namespace PairSupport
variable (P : PairSupport R S)

theorem left_closed : R.IsClosedSupport P.left where
  unit {i} h := by
    obtain ⟨u,v,e,_,p⟩ := P.unit
    by_cases a : i = u
    · exact ⟨v,a.symm ▸ p⟩
    exact False.elim (h (by rw [← e,Module.Basis.repr_self,Finsupp.single_eq_of_ne a]))
  dual := by rintro _ ⟨j,h⟩; exact ⟨_,P.dual h⟩
  mul := P.left_mul

theorem right_closed : S.IsClosedSupport P.right where
  unit {i} h := by
    obtain ⟨u,v,_,e,p⟩ := P.unit
    by_cases a : i = v
    · exact ⟨u,a.symm ▸ p⟩
    exact False.elim (h (by rw [← e,Module.Basis.repr_self,Finsupp.single_eq_of_ne a]))
  dual := by rintro _ ⟨j,h⟩; exact ⟨_,P.dual h⟩
  mul := P.right_mul

def fst : Subgrading R P.Block :=
  ⟨P.leftUnit,P.left,P.left_closed,P.degree,P.degree_surj,P.degree_mul⟩

def snd : Subgrading S P.Block :=
  ⟨P.rightUnit,P.right,P.right_closed,P.degree',P.degree'_surj,P.degree'_mul⟩

@[ext] theorem ext {P Q : PairSupport R S} (e : ∀ i j, P.rel i j ↔ Q.rel i j) : P = Q := by
  have eq : P.rel = Q.rel := funext fun i => funext fun j => propext (e i j)
  cases P
  cases Q
  congr

/-- Every closed support is the fiber product of its two projections. -/
theorem fiberProduct_eq : P.fst.fiberProduct P.snd = P := by
  ext i j
  constructor
  · rintro ⟨a,b,e⟩
    exact (P.matched ⟨i,a⟩ ⟨j,b⟩).mpr e
  intro h
  exact ⟨⟨j,h⟩,⟨i,h⟩,(P.matched _ _).mp h⟩

end PairSupport
end CatLib
