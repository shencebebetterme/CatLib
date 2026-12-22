/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 02:43:41 +08:00
-/
module

public import CatLib.LinearAlgebra.ScottEigenbasis
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-! # A six-dimensional representation with a nonscalar endomorphism

Suppose the product of two operators has order dividing three and
nontrivial determinant. If one factor is an involution and the other
has a repeated eigenvalue, the common centralizer has dimension at least two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Scott
open Module LinearMap
open scoped Classical
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "I" => Fin 6

private theorem fiber_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (g : I → ι) (u : ι → ℂ) :
    ∑ j, (Fintype.card {i // g i = j})^2 ≤
      Fintype.card {p : I × I // u (g p.1) = u (g p.2)} := by
  let J := (j : ι) × ({i // g i = j} × {i // g i = j})
  let f : J → {p : I × I // u (g p.1) = u (g p.2)} :=
    fun p => ⟨(p.2.1.val,p.2.2.val),congrArg u (p.2.1.property.trans p.2.2.property.symm)⟩
  have inj : Function.Injective f := by
    rintro ⟨j,⟨a,ha⟩,⟨b,hb⟩⟩ ⟨k,⟨c,hc⟩,⟨d,hd⟩⟩ e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (c,d) from congrArg Subtype.val e)
    have : j = k := ha.symm.trans hc
    cases this
    rfl
  simpa [J,Fintype.card_sigma,pow_two] using Fintype.card_le_of_injective f inj

private theorem total {ι : Type*} [Fintype ι] [DecidableEq ι] (g : I → ι) :
    ∑ j, Fintype.card {i // g i = j} = 6 := by
  simpa [Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv g)

theorem involution (d : finrank ℂ V = 6) (A : V ≃ₗ[ℂ] V) (h : A.toLinearMap^2 = 1)
    (m : ℕ) (small : m ≤ 18 ∨ (m ≤ 20 ∧ LinearMap.det A.toLinearMap = 1)) :
    m ≤ finrank ℂ (ker (diff A)) := by
  obtain ⟨b,z,e,w⟩ := periodic_basis d _ (by decide : 2 ≠ 0) h
  apply le_trans _ (count b z A e)
  let u : Fin 2 → ℂ := ![1,-1]
  have r (i) : ∃ j, z i = u j := by
    rcases sq_eq_one_iff.mp (w i) with p|p
    · exact ⟨0,p⟩
    · exact ⟨1,p⟩
  choose g hg using r
  simp_rw [hg]
  apply le_trans _ (fiber_bound g u)
  have a := total g
  rw [Fin.sum_univ_two] at a ⊢
  have eq := det b A.toLinearMap z e
  simp_rw [hg] at eq
  rw [← Fintype.prod_fiberwise' g u,Fin.prod_univ_two] at eq
  simp only [Finset.prod_const,Finset.card_univ] at eq
  have bound (x y : ℕ) (e : x+y = 6)
      (f : LinearMap.det A.toLinearMap = (1:ℂ)^x * (-1)^y) : m ≤ x^2+y^2 := by
    rcases small with w|⟨w,p⟩
    · nlinarith [sq_nonneg ((x:ℤ)-y)]
    have ne : y ≠ 3 := by
      intro r
      rw [r,p] at f
      norm_num at f
    rcases lt_or_gt_of_ne ne with r|r <;> nlinarith
  exact bound _ _ a eq

theorem third (d : finrank ℂ V = 6) (A : V ≃ₗ[ℂ] V) (h : A.toLinearMap^3 = 1)
    (ne : LinearMap.det A.toLinearMap ≠ 1) (ω : ℂ) (q : ω^2+ω+1 = 0) :
    13 ≤ finrank ℂ (ker (diff A)) := by
  obtain ⟨b,z,e,w⟩ := periodic_basis d _ (by decide : 3 ≠ 0) h
  apply le_trans _ (count b z A e)
  let u : Fin 3 → ℂ := ![1,ω,ω^2]
  have r (i) : ∃ j, z i = u j := by
    have eq : (z i - 1) * ((z i - ω) * (z i - ω^2)) = 0 := by
      linear_combination w i + (1-z i)*(z i-ω+1) * q
    rcases mul_eq_zero.mp eq with p|p
    · exact ⟨0,sub_eq_zero.mp p⟩
    rcases mul_eq_zero.mp p with a|a
    · exact ⟨1,sub_eq_zero.mp a⟩
    · exact ⟨2,sub_eq_zero.mp a⟩
  choose g hg using r
  rw [det b _ z e] at ne
  simp_rw [hg] at ne ⊢
  apply le_trans _ (fiber_bound g u)
  have a := total g
  rw [← Fintype.prod_fiberwise' g u,Fin.prod_univ_three] at ne
  simp only [Finset.prod_const,Finset.card_univ] at ne
  rw [Fin.sum_univ_three] at a ⊢
  have bound (x y t : ℕ) (e : x+y+t=6) (h : (1:ℂ)^x * ω^y * (ω^2)^t ≠ 1) :
      13 ≤ x^2+y^2+t^2 := by
    by_contra! bad
    have p (u v w : ℕ) (e : u+v+w=6) (b : u^2+v^2+w^2 < 13) : u = 2 := by
      have : u ≤ 6 := by omega
      interval_cases u <;> nlinarith [sq_nonneg ((v:ℤ)-w)]
    have p₁ := p x y t e bad
    have p₂ := p y x t (by omega) (by linarith)
    have p₃ : t = 2 := by omega
    subst x y t
    apply h
    linear_combination (ω^3+1)*(ω-1)*q
  exact bound _ _ _ a ne


theorem repeated (b : Basis I ℂ V) (z : I → ℂ) (A : V ≃ₗ[ℂ] V)
    (e : ∀ i, A (b i) = z i • b i) (h : z 0 = z 5) :
    8 ≤ finrank ℂ (ker (diff A)) := by
  let p : Fin 8 → I × I := ![(0,0),(1,1),(2,2),(3,3),(4,4),(5,5),(0,5),(5,0)]
  have inj : ∀ i j, p i = p j → i = j := by decide +kernel
  have good (i) : z (p i).1 = z (p i).2 := by
    fin_cases i <;> first | rfl | exact h | exact h.symm
  refine le_trans ?_ (count b z A e)
  simpa using Fintype.card_le_of_injective
    (fun i => (⟨p i,good i⟩ : {p : I × I // z p.1 = z p.2}))
    (fun i j t => inj i j (congrArg Subtype.val t))


theorem common (b : Basis I ℂ V) (z : I → ℂ) (A D : V ≃ₗ[ℂ] V)
    (e : ∀ i, A (b i) = z i • b i)
    (alt : z 0 = z 5 ∨ LinearMap.det D.toLinearMap = 1)
    (d2 : D.toLinearMap^2 = 1) (t3 : (A.trans D).toLinearMap^3 = 1)
    (ne : LinearMap.det (A.trans D).toLinearMap ≠ 1) (ω : ℂ) (q : ω^2+ω+1 = 0) :
    2 ≤ finrank ℂ (ker (diff A) ⊓ ker (diff D) : Submodule ℂ _) := by
  have d : finrank ℂ V = 6 := by simp [finrank_eq_card_basis b]
  have t := third d (A.trans D) t3 ne ω q
  have j := inequality A D
  rw [d] at j
  rcases alt with r|r
  · have a := repeated b z A e r
    have f := involution d D d2 18 (.inl le_rfl)
    omega
  · have a : 6 ≤ finrank ℂ (ker (diff A)) := by
      refine le_trans ?_ (count b z A e)
      simpa using Fintype.card_le_of_injective
        (fun i => (⟨(i,i),rfl⟩ : {p : I × I // z p.1 = z p.2}))
        (fun i j t => congrArg (fun a => a.val.1) t)
    have f := involution d D d2 20 (.inr ⟨le_rfl,r⟩)
    omega

end CatLib.Scott
