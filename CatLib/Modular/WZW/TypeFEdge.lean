/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:20:24 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeReverse
public import CatLib.Modular.WZW.FundamentalSeparation
public import CatLib.Modular.WZW.SimpleWeightMultiplicity
public import CatLib.Modular.WZW.TypeFReverse
public import CatLib.Modular.WZW.TypeFInduction
public import CatLib.Modular.WZW.TypeFFusion
public import CatLib.Modular.WZW.TypeFDiagonal
public import CatLib.Modular.WZW.PhaseTests
public import CatLib.Modular.WZW.ProbeCount
public import CatLib.Modular.WZW.ClosedBalancing
public import CatLib.Modular.WZW.TypeFTwistShift
public import CatLib.Modular.WZW.ProbeBalancing

/-! # Signs of the F₄ vector multiplicities

A nonzero short-root shift has multiplicity at most one. The two
zero-weight basis vectors give a separate bound on the diagonal.
Consequently every comparison with known dimensions is nonpositive.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeF
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k)
local notation "T" => F₄
local notation "V" => vector hk
local notation "L" => Weight (T) k
local notation "W" => Weight (T) (k+1)

theorem vector_multiplicity (a c : L) (j : Bool × Fin 12)
    (hj : c.degree = a.degree + step j) :
    Module.finrank ℂ (c.integrableModule ⟶ a.integrableModule ⊗ (V).integrableModule) ≤ 1 := by
  refine Weight.multiplicity_of_unique_degree hk a (V) (closedLabel c) ?_
  intro u w hu hw
  exact (vector_step_index hk j).unique (add_left_cancel (hu.symm.trans hj))
    (add_left_cancel (hw.symm.trans hj))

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

theorem vector_edge (a c : L) (j : Bool × Fin 12) (hj : c.degree = a.degree + step j) :
    F₄.verlinde k (V) a c = 1 := by
  have hne : c ≠ a := by
    rintro rfl
    exact step_ne_zero j (left_eq_add.mp hj)
  exact (vector_verlinde hk a c hne).trans (ite_eq_left ⟨j,hj⟩)

def Accurate (a : L) : Prop :=
  F₄.probeValue k a.integrableModule 0 = (a.qdim : ℂ)

/-- The row agrees with the formal rule for every choice of direct-sum splitting. -/
def Solved (a : L) : Prop :=
  ∀ ⦃m : ℕ⦄ (f : Fin m → W)
    (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W), probeDifference hk a (V) f x = 0

def Known (hk : 1 ≤ k) (x : W) : Prop :=
  (∀ c : L, x = closedLabel c → Accurate c) ∧
    (F₄.level x.val = k+1 → F₄.probeValue k (x.closedModule hk) 0 = 0)

theorem known_interior (c : L) (hc : Accurate c) : Known hk (closedLabel c) := by
  refine ⟨fun b e => closedLabel_injective e ▸ hc,fun e => ?_⟩
  exact ((Nat.ne_of_lt (Nat.lt_succ_of_le c.property)) e).elim

theorem accurate_step (a c : L) (ha : Accurate a) (h : Solved hk a)
    (i : Bool × Fin 12) (hi : c.degree = a.degree + step i) : Accurate c := by
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hk).le)
  exact dimension_of_edge hk a (V) g d c ha (vector_edge hk a c i hi)
    (vector_multiplicity hk a c i hi) (h g d _)

theorem known_step (a : L) (x : W) (ha : Accurate a) (h : Solved hk a)
    (i : Fin 12) (hi : x.degree = a.degree + eps i)
    (ho : ∀ {m : ℕ} (f : Fin m → W)
      (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun j => (f j).closedModule hk),
      ∃ j, f j = x) : Known hk x := by
  refine ⟨?_,?_⟩
  · rintro c rfl
    exact accurate_step hk a c ha h (true,i) hi
  intro hw
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hk).le)
  obtain ⟨j,rfl⟩ := ho g d
  exact probeDifference_wall hk a (V) g j hw (h g d _)

variable (a : Weight F₄ k) {m : ℕ} (f : Fin m → Weight F₄ (k+1))
  (e : a.integrableModule ⊗ (vector hk).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
local notation "D" => probeDifference hk a (V) f

theorem known_wall (x : W) (hx : Known hk x) (hw : F₄.level x.val = k+1) :
    (D) x = 0 := by
  have ne (c : L) : closedLabel c ≠ x := by
    rintro rfl
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le c.property)) hw
  simp only [probeDifference,ne,ite_false,Finset.sum_const_zero,mul_zero,sub_zero]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  split
  · rename_i hi
    rw [hi]
    exact hx.2 hw
  rfl

include e

theorem edge_nonpos (ha : Accurate a) (x : W) (hx : Known hk x) (i : Bool × Fin 12)
    (hi : x.degree = a.degree + step i) : RealNonpos ((D) x) := by
  by_cases hw : F₄.level x.val = k+1
  · exact ⟨0,le_rfl,(known_wall hk a f x hx hw).trans Complex.ofReal_zero.symm⟩
  let c : L := ⟨x.val,by have := x.property; omega⟩
  exact probeDifference_nonpos hk a (V) f e c 1 ha (hx.1 c rfl)
    ((vector_edge hk a c i hi).trans Nat.cast_one.symm) (vector_multiplicity hk a c i hi)

theorem edge_zero (ha : Accurate a) (x : W) (hx : Known hk x) (i : Bool × Fin 12)
    (hi : x.degree = a.degree + step i) (ho : ∃ j, f j = x) : (D) x = 0 := by
  by_cases hw : F₄.level x.val = k+1
  · exact known_wall hk a f x hx hw
  let c : L := ⟨x.val,by have := x.property; omega⟩
  exact probeDifference_of_edge hk a (V) f e c ha (hx.1 c rfl)
    (vector_edge hk a c i hi) (vector_multiplicity hk a c i hi) ho

theorem diagonal_nonpos (ha : Accurate a) : RealNonpos ((D) (closedLabel a)) := by
  refine probeDifference_nonpos hk a (V) f e a _ ha ha ?_ (diagonal_bound hk a)
  rw [vector_verlinde_self]
  split_ifs <;> simp_all
  norm_num

theorem reverse_zero (ha : Accurate a) (c : L) (hc : Accurate c) (h : Solved hk c)
    (i : Fin 12) (he : c.degree = a.degree + -eps i) :
    (D) (closedLabel c) = 0 := by
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk c (V)
    (Nat.add_le_add c.property (vector_level hk).le)
  have hv := vector_edge hk c a (true,i)
    (show a.degree = c.degree + eps i by rw [he,neg_add_cancel_right])
  obtain ⟨u,hu⟩ := reverse_vector hk c a
    (retract_of_probeDifference hk c (V) g d a (hv ▸ one_ne_zero) (h g d _))
  exact edge_zero hk a f e ha _ (known_interior hk c hc) (false,i) he
    (occurs_of_nonzero hk a (V) f e c u hu)

end CatLib.WZW.TypeF
