/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 12:24:55 +08:00
-/
module

public import CatLib.Models.WZW.WittGeneration.Residue
public import CatLib.FusionCategory.Signature.Pointed.Generation

/-! # Generating the pointed Witt subgroup with type A at level one and the Ising class -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Generation
open CategoryTheory MonoidalCategory BraidedCategory Limits FusionCenter DynkinType
open Signature Signature.Pointed
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option backward.isDefEq.respectTransparency false

open Witt
variable (S : AddSubgroup (WittGroup ℂ))
  (one : ∀ (n : ℕ) (hn : 1 ≤ n), quantumClass (.A n hn) 1 ∈ S)

include one

theorem cyclic (m : ℕ) (hm : 1 < m) :
    ∃ X : Witt.Model ℂ, Spectrum X m ∧ classOf X ∈ S := by
  cases m with
  | zero => omega
  | succ n =>
    let : NeZero n := ⟨by omega⟩
    exact ⟨levelOne n,spectrum n,one n (NeZero.pos n)⟩

/-- Choose a smaller nonresidue and retain the prime-order factor
of the corresponding level-one category. Its difference with the
first prime-order generator cannot vanish. -/
theorem difference {p : ℕ} (hp : p.Prime) (odd : p ≠ 2)
    (ih : ∀ m < p, ∀ {x}, Presents x m → x ∈ S) :
    ∃ y, Presents y (p^2) ∧ y ∈ S ∧ y ≠ 0 := by
  obtain ⟨r,lo,hi,ns⟩ := nonresidue hp odd
  obtain ⟨X,x,u⟩ := cyclic S one p hp.one_lt
  obtain ⟨Y,y,v⟩ := cyclic S one (p*r) (one_lt_mul_of_lt_of_le hp.one_lt lo.le)
  have cop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hi)
  obtain ⟨A,B,⟨t⟩,a,b,d,f⟩ := split_product (X:=Y) y.1 y.2.1 cop
  have m : classOf A ∈ S := by
    rw [← t.add] at v
    simpa using S.sub_mem v (ih r hi ⟨B,rfl,b,f⟩)
  refine ⟨classOf X + -classOf A,?_,S.add_mem u (S.neg_mem m),?_⟩
  · rw [sq]
    exact Presents.add ⟨X,rfl,x.1,x.2.1⟩ (Presents.neg ⟨A,rfl,a,d⟩)
  intro eq
  have fx := anisotropic_of_squarefree (X:=X) (integral_of_pointed ℂ x.1)
    hp.squarefree x.2.1
  have fa := anisotropic_of_squarefree (X:=A) (integral_of_pointed ℂ a)
    hp.squarefree d
  obtain ⟨E⟩ := anisotropic_unique (sub_eq_zero.mp eq) fx fa
  exact ns (embedding_test hp.one_lt (by omega) x y (E.equiv.functor ⋙ t.F))

theorem generate (spin : classOf Ising.model ∈ S) : pointedSubgroup ℂ ≤ S := by
  intro x hx
  obtain ⟨n,h⟩ := presents_iff.mp hx
  clear hx
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have pos := h.pos
    by_cases unit : n = 1
    · subst n
      obtain ⟨X,rfl,_,d⟩ := h
      rw [Nat.cast_one] at d
      rw [zero_of_units X ((fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits ℂ).mp d)]
      exact S.zero_mem
    obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd unit
    let m := ordProj[p] n
    let k := ordCompl[p] n
    have nk : m*k = n := Nat.ordProj_mul_ordCompl_eq_self ..
    have gt : 1 < m := hp.one_lt.trans_le (Nat.le_of_dvd (pow_pos hp.pos _)
      (Nat.dvd_ordProj_of_dvd pos.ne' hp dv))
    have small : k < n := by
      have pk : 0 < k := Nat.pos_of_mul_pos_left (nk.symm ▸ pos : 0 < m*k)
      exact (lt_mul_of_one_lt_left pk gt).trans_eq nk
    have cop : Nat.Coprime m k := (Nat.coprime_ordCompl hp pos.ne').pow_left _
    obtain ⟨y,z,g,f,rfl⟩ := (show Presents x (m*k) by rwa [nk]).split cop
    refine S.add_mem ?_ (ih k small f)
    obtain ⟨U,u,w⟩ := cyclic S one _ hp.one_lt
    apply primary_mem S hp ⟨_,⟨U,rfl,u.1,u.2.1⟩,w⟩ spin _ g
    exact fun odd => difference S one hp odd fun l lt _ a => ih l (lt.trans_le (Nat.le_of_dvd pos dv)) a

end CatLib.WZW.Generation
