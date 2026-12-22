/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:03:21 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.SmallObjects

/-! # The Izumi–Xu extension of Appendix A, Theorem A.5.1 -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] xuFusion
local instance : RigidCategory IX := xuFusion.rigid
open Finset

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]
    (p : Witt.Product ambient four (Witt.center ℂ V))

theorem ratio : δ / Real.sqrt 3 = (Real.sqrt 3 + Real.sqrt 7)/2 := by
  rw [div_eq_iff (by positivity),δ,show (21:ℝ) = 7*3 by norm_num,Real.sqrt_mul (by norm_num)]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

variable [Fintype (SimpleClass V)] (γ : FusionGrading ℂ V Parity)

include p in
/-- The three additional objects are all the remaining odd simples, and occur
with multiplicity one in the product of the fundamental and exceptional objects. -/
theorem odd_simples (f : γ.IsFaithful) (x : SimpleClass V)
    (a : γ.degree x = 1) (b : fusionFPDim ℂ x.rep = δ) :
    ∃ (m : SimpleClass V) (s : Finset (SimpleClass V)),
      fusionFPDim ℂ m.rep = Real.sqrt 3 ∧ m ∉ s ∧ s.card = 3 ∧
      (∀ l, γ.degree l ≠ 1 ↔ l = m ∨ l ∈ s) ∧
      ∀ l ∈ s, fusionMultiplicity ℂ m.rep x.rep l.rep = 1 ∧
        fusionFPDim ℂ l.rep = (Real.sqrt 3 + Real.sqrt 7)/2 := by
  obtain ⟨m,c⟩ := witness_fundamental p
  have n := odd_of_dimension p γ f x m a b c
  have sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let s := (univ.filter (fun i => γ.degree i = γ.degree m)).erase m
  obtain ⟨r,t⟩ := FusionGrading.small_column γ m x a
    (by dsimp only; rw [mass p γ f,c,sq,b]) (by dsimp only; rw [c]; nlinarith)
    (by dsimp only; rw [c,sq,b]; exact large)
  dsimp only at r t
  rw [c,sq] at r
  refine ⟨m,s,c,notMem_erase _ _,?_,?_,?_⟩
  · exact_mod_cast r
  · have z : ∀ a b : Parity, a ≠ 1 → b ≠ 1 → a = b := by decide
    intro l
    by_cases e : l = m
    · simp [e,n]
    simp [s,e]
    exact ⟨fun u => z _ _ u n,fun u => u.symm ▸ n⟩
  · intro l hl
    obtain ⟨v,w⟩ := t l hl
    rw [b,c,ratio] at w
    exact ⟨v,w⟩

/-- All three conclusions hold for the same category and grading. -/
theorem extension :
    ∃ (B : Type 1) (_ : Category.{0} B) (_ : FusionCategory ℂ B)
      (_ : Fintype (SimpleClass B)) (G : IX ⥤ B) (d : FusionGrading ℂ B Parity)
      (m : SimpleClass B) (s : Finset (SimpleClass B)),
      IsPseudoUnitary B ∧ Nonempty (Witt.Product ambient four (Witt.center ℂ B)) ∧
      G.Additive ∧ G.Linear ℂ ∧ Nonempty G.Monoidal ∧ Nonempty G.FullyFaithful ∧
      d.IsFaithful ∧ d.component ℂ B 1 = G.essImage ∧
      fusionFPDim ℂ m.rep = Real.sqrt 3 ∧ m ∉ s ∧ s.card = 3 ∧
      (∀ l, d.degree l ≠ 1 ↔ l = m ∨ l ∈ s) ∧
      ∀ l ∈ s, fusionFPDim ℂ l.rep = (Real.sqrt 3 + Real.sqrt 7)/2 := by
  obtain ⟨B,c,b,pu,⟨q⟩⟩ := witness
  let ft := SimpleClass.fintype ℂ B
  obtain ⟨G,d,ad,lin,⟨mon⟩,⟨ff⟩,f,e⟩ := witness_grading q
  obtain ⟨x,a,h⟩ := neutral_vector d G ff e
  obtain ⟨m,s,r,n,k,u,v⟩ := odd_simples q d f x a h
  exact ⟨B,c,b,ft,G,d,m,s,pu,⟨q⟩,ad,lin,⟨mon⟩,⟨ff⟩,f,e,r,n,k,u,fun l hl => (v l hl).2⟩

end CatLib.WZW.ExceptionalThree
