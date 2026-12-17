/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:09:22 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeReverse
public import CatLib.Modular.WZW.FundamentalSeparation
public import CatLib.Modular.WZW.SimpleWeightMultiplicity
public import CatLib.Modular.WZW.TypeGReverse
public import CatLib.Modular.WZW.TypeGInduction
public import CatLib.Modular.WZW.TypeGFusion
public import CatLib.Modular.WZW.TypeGResidual
public import CatLib.Modular.WZW.TypeGTwistShift
public import CatLib.Modular.WZW.ProbeBalancing

/-! # Induction along positive G₂ vector steps

Every negative short-root step has an interior source when reversed.
The measure orders the labels by a strictly dominant functional.
After reversal only the original label and positive steps can contribute.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeG
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => G₂
local notation "V" => vector hk
local notation "L" => Weight (T) k
local notation "W" => Weight (T) (k+1)

theorem vector_multiplicity : MultiplicityFree hk (V) :=
  fun a c => Weight.multiplicity_of_injective_degree hk a _ c (vector_degree_injective hk)

theorem vector_difference_support (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
    x = closedLabel a ∨ ∃ j, x.degree = a.degree + step j := by
  rcases probeDifference_support hk a (V) f x hx with ⟨i,rfl⟩ | ⟨c,rfl,hc⟩
  · obtain ⟨j,hj,_⟩ := Weight.highest_component hk a (V) _ _
      (closed_inclusion_ne_zero hk a (V) f e i)
    rcases vector_support hk j with hz|⟨l,hl⟩
    · rw [hz,add_zero] at hj
      exact Or.inl (Weight.degree_injective hj)
    exact Or.inr ⟨l,by rw [hj,hl]⟩
  by_cases h : c = a
  · exact Or.inl (congrArg closedLabel h)
  rw [vector_verlinde hk a c h] at hc
  right
  by_contra he
  exact hc (ite_eq_right he)

def size (a : L) : ℕ := 5 * a.val 0 + 3 * a.val 1

theorem negative_interior (a : L) (x : W) (i : Fin 3)
    (hi : x.degree = a.degree + (-eps i)) :
    ∃ c : L, closedLabel c = x ∧ size c < size a ∧ a.degree = c.degree + eps i := by
  have h0 := congrFun hi 0
  have h1 := congrFun hi 1
  have h := a.property
  rw [level_eq] at h
  have hl : 2 * x.val 0 + x.val 1 ≤ k ∧ 5 * x.val 0 + 3 * x.val 1 < size a := by
    fin_cases i <;> simp [Weight.degree, eps, size] at h0 h1 ⊢ <;> omega
  exact ⟨⟨x.val, by rw [level_eq]; exact hl.1⟩, rfl, hl.2,
    show a.degree = x.degree + eps i by rw [hi,neg_add_cancel_right]⟩

theorem vector_edge (a c : L) (j : Bool × Fin 3) (hj : c.degree = a.degree + step j) :
    G₂.verlinde k (V) a c = 1 := by
  have hne : c ≠ a := by
    rintro rfl
    exact step_ne_zero j (left_eq_add.mp hj)
  exact (vector_verlinde hk a c hne).trans (ite_eq_left ⟨j,hj⟩)

def VectorBalance : Prop :=
  ∀ (a : L) {m : ℕ} (f : Fin m → W),
    (a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk) →
    ∑ i, G₂.probeValue k ((f i).closedModule hk) 0 * closedTwist k (f i) =
      G₂.probeValue k a.integrableModule 0 * G₂.probeValue k (V).integrableModule a.val *
      a.twist * (V).twist

theorem difference_of_balancing (hb : VectorBalance hk) (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) : probeDifference hk a (V) f x = 0 := by
  induction a using WellFounded.induction (measure (size (k := k))).wf generalizing m x with
  | h a ih =>
    obtain ⟨hr,hi⟩ := twist_tests hk a (V) f (vector_character hk) (hb a f e)
    refine residual_zero hk a (probeDifference hk a (V) f) (fun y => closedTwist k y / a.twist)
      (div_self a.twist_ne_zero) ?_ ?_ ?_ hr hi ?_ x
    · intro y i h
      rw [twist_shift k a y i h,mul_div_cancel_left₀ _ a.twist_ne_zero]
    · intro y hy
      rcases vector_difference_support hk a f e y hy with h | ⟨⟨s,i⟩,h⟩
      · exact Or.inl h
      cases s with
      | true => exact Or.inr ⟨i,h⟩
      | false =>
        obtain ⟨c,rfl,lt,hc⟩ := negative_interior a y i h
        obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk c (V)
          (Nat.add_le_add c.property (vector_level hk).le)
        exact (hy (reverse_difference hk c (V) a (vector_multiplicity hk)
          (vector_edge hk c a (true,i) hc) (vector_edge hk a c (false,i) h)
          (reverse_vector hk c a) g d (ih c lt g d (closedLabel a)) f e)).elim
    · exact probeDifference_sum hk a (V) f e (vector_character hk) (G₂.one_mem_probeSpace k)
    exact probeDifference_sum hk a (V) f e (vector_character hk)
      (mem_probeSpace (V) (vector_character hk))

end CatLib.WZW.TypeG
