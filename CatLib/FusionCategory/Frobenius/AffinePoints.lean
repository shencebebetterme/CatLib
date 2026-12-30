/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:55:30 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineInterpolation
public import CatLib.FusionCategory.Frobenius.PointClasses

/-! # Frobenius lists for the complement of a hypersurface

Use one finite extension of each positive degree and count each
rational point once. We need only conjugacy compatibility of the
representatives when the ground field is enlarged.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Affine
open Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {J A k : Type} [Group A] [Field k] [Finite k] {t : ℕ} [Fact t.Prime] [CharP k t]
  {D : MvPolynomial J k}

abbrev Ext (k : Type) [Field k] [Finite k] (t : ℕ) [Fact t.Prime] [CharP k t] (n : ℕ+) :=
  FiniteField.Extension k t n.val

abbrev Point (D : MvPolynomial J k) (t : ℕ) [Fact t.Prime] [CharP k t] (n : ℕ+) :=
  {x : J → Ext k t n // MvPolynomial.aeval x D ≠ 0}

theorem dim {n : ℕ+} (P : PowerBasis k (Ext k t n)) : P.dim = n.val :=
  P.finrank.symm.trans (FiniteField.finrank_extension k t n.val)

theorem extend_point {n m : ℕ+} (x : Point D t n) (u : Ext k t n →ₐ[k] Ext k t m) :
    MvPolynomial.aeval (fun i => u (x.val i)) D ≠ 0 := by
  rw [← MvPolynomial.comp_aeval,AlgHom.comp_apply]
  exact (map_ne_zero_iff u u.injective).mpr x.property

def change {n m : ℕ+} (x : Point D t n) (u : Ext k t n →ₐ[k] Ext k t m) : Point D t m :=
  ⟨_,extend_point x u⟩

theorem from_base (x : J → k) (h : MvPolynomial.aeval x D ≠ 0) (n : ℕ+) :
    Nonempty (Point D t n) := by
  let u := Algebra.ofId k (Ext k t n)
  refine ⟨⟨fun i => u (x i),?_⟩⟩
  rw [← MvPolynomial.comp_aeval,AlgHom.comp_apply]
  exact (map_ne_zero_iff u u.injective).mpr h

structure Classes (D : MvPolynomial J k) (t : ℕ) [Fact t.Prime] [CharP k t]
    (A : Type) [Group A] where
  frob : ∀ n : ℕ+, Point D t n → A
  powers : ∀ n m : ℕ+, ∀ x : Point D t n, ∀ u : Ext k t n →ₐ[k] Ext k t (n*m),
    IsConj (frob _ (change x u)) (frob _ x ^ m.val)

namespace Classes
variable [Finite J] (C : Classes D t A)

def values (n : ℕ) : Multiset A :=
  if hn : 0 < n then
    let := Fintype.ofFinite (Point D t ⟨n,hn⟩)
    Finset.univ.val.map (C.frob ⟨n,hn⟩)
  else 0

theorem mem {n : ℕ} (hn : 0 < n) {a : A} :
    a ∈ C.values n ↔ ∃ x : Point D t ⟨n,hn⟩, C.frob _ x = a := by
  simp only [values,dite_eq_left hn,Multiset.mem_map,Finset.mem_val,Finset.mem_univ,true_and]

def lists (somePoint : ∃ n : ℕ+, Nonempty (Point D t n)) : PointClasses A where
  points := C.values
  nonempty := by
    obtain ⟨n,⟨x⟩⟩ := somePoint
    exact ⟨_,n.pos,C.frob n x,(C.mem n.pos).mpr ⟨x,rfl⟩⟩
  extend := by
    intro b hb w hw m hm
    obtain ⟨x,rfl⟩ := (C.mem hb).mp hw
    let d : ℕ+ := ⟨b,hb⟩
    let e : ℕ+ := ⟨m,hm⟩
    obtain ⟨u⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k)
      (K := Ext k t d) (L := Ext k t (d*e)) (by
        rw [FiniteField.finrank_extension,FiniteField.finrank_extension]
        exact dvd_mul_right b m)
    exact ⟨C.frob _ (change x u),(C.mem (Nat.mul_pos hb hm)).mpr ⟨_,rfl⟩,C.powers d e x u⟩

def tests (somePoint : ∃ n : ℕ+, Nonempty (Point D t n)) : FrobeniusPoints A := (C.lists somePoint).tests 1 2 one_pos one_lt_two

theorem represents (somePoint : ∃ n : ℕ+, Nonempty (Point D t n)) {n : ℕ+} (a : Point D t n) :
    C.frob n a ∈ (C.tests somePoint).points n :=
  (C.mem n.pos).mpr ⟨a,rfl⟩

/-- Interpolate representatives of any finite set of point classes
in distinct positive degrees. -/
theorem interpolate_points (S : Finset ℕ) (w : ℕ → A) (ne : S.Nonempty)
    (h : ∀ n ∈ S, 0 < n ∧ w n ∈ C.values n) :
    ∃ f : J → k[X], MvPolynomial.aeval f D ≠ 0 ∧
      (MvPolynomial.aeval f D).natDegree ≤ D.totalDegree * ∑ n ∈ S, n ∧
      ∀ n ∈ S, ∃ (hn : 0 < n) (P : PowerBasis k (Ext k t ⟨n,hn⟩)) (x : Point D t ⟨n,hn⟩),
        C.frob _ x = w n ∧ ∀ j, aeval P.gen (f j) = x.val j := by
  have : Nonempty S := ne.to_subtype
  let d (i : S) : ℕ+ := ⟨i,(h i i.property).1⟩
  let P (i : S) := Field.powerBasisOfFiniteOfSeparable k (Ext k t (d i))
  have deg (i : S) : (P i).dim = i.val := dim _
  have inj : Function.Injective fun i => (P i).dim := by
    intro i j e
    exact Subtype.ext ((deg i).symm.trans (e.trans (deg j)))
  choose x hx using fun i : S => (C.mem (d i).pos).mp (h i i.property).2
  obtain ⟨f,_,ev,nz,b⟩ := through_open P inj D (fun i => (x i).val) (fun i => (x i).property)
  have sum : (∑ i, (P i).dim) = ∑ n ∈ S, n := by
    simp only [deg]
    exact Finset.sum_attach S id
  rw [sum] at b
  refine ⟨f,nz,b,?_⟩
  intro n hn
  exact ⟨(h n hn).1,P ⟨n,hn⟩,x ⟨n,hn⟩,hx ⟨n,hn⟩,ev ⟨n,hn⟩⟩

end Classes
end CatLib.Frobenius.External.Companion.Affine
