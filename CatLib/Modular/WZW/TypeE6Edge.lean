/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:42:38 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeReverse
public import CatLib.Modular.WZW.FundamentalSeparation
public import CatLib.Modular.WZW.SimpleWeightMultiplicity
public import CatLib.Modular.WZW.TypeE6Fusion
public import CatLib.Modular.WZW.TypeE6Induction
public import CatLib.Modular.WZW.PhaseTests
public import CatLib.Modular.WZW.ProbeCount
public import CatLib.Modular.WZW.ClosedBalancing
public import CatLib.Modular.WZW.TypeE6TwistShift
public import CatLib.Modular.WZW.ProbeBalancing

/-! # Signs and reversibility of the E₆ minuscule multiplicities -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k : ℕ} (hk : 1 ≤ k) (s : Bool)
local notation "T" => E₆
local notation "V" => vector hk s
local notation "L" => Weight (T) k
local notation "W" => Weight (T) (k+1)

theorem vector_difference_support (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
    ∃ j, x.degree = a.degree + step (s,j) := by
  rcases probeDifference_support hk a (V) f x hx with ⟨i,rfl⟩ | ⟨c,rfl,hc⟩
  · exact vector_summand hk s a _ _ (closed_inclusion_ne_zero hk a (V) f e i)
  rw [vector_verlinde hk s a c] at hc
  by_contra he
  exact hc (ite_eq_right he)

theorem vector_edge (a c : L) (j : Fin 27) (hj : c.degree = a.degree + step (s,j)) :
    E₆.verlinde k (V) a c = 1 := by
  exact (vector_verlinde hk s a c).trans (ite_eq_left ⟨j,hj⟩)

def Accurate (a : L) : Prop :=
  E₆.probeValue k a.integrableModule 0 = (a.qdim : ℂ)

/-- The row agrees with the formal rule for every choice of direct-sum splitting. -/
def Solved (a : L) : Prop :=
  ∀ ⦃m : ℕ⦄ (f : Fin m → W)
    (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W), probeDifference hk a (V) f x = 0

def Known (hk : 1 ≤ k) (x : W) : Prop :=
  (∀ c : L, x = closedLabel c → Accurate c) ∧
    (E₆.level x.val = k+1 → E₆.probeValue k (x.closedModule hk) 0 = 0)

theorem known_interior (c : L) (hc : Accurate c) : Known hk (closedLabel c) := by
  refine ⟨fun b e => closedLabel_injective e ▸ hc,fun e => ?_⟩
  exact ((Nat.ne_of_lt (Nat.lt_succ_of_le c.property)) e).elim

theorem accurate_step (a c : L) (ha : Accurate a) (h : Solved hk s a)
    (i : Fin 27) (hi : c.degree = a.degree + step (s,i)) : Accurate c := by
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hk s).le)
  exact dimension_of_edge hk a (V) g d c ha (vector_edge hk s a c i hi)
    (vector_multiplicity hk s a (closedLabel c)) (h g d _)

theorem known_step (a : L) (x : W) (ha : Accurate a) (h : Solved hk s a)
    (i : Fin 27) (hi : x.degree = a.degree + step (s,i))
    (ho : ∀ {m : ℕ} (f : Fin m → W)
      (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun j => (f j).closedModule hk),
      ∃ j, f j = x) : Known hk x := by
  refine ⟨?_,?_⟩
  · rintro c rfl
    exact accurate_step hk s a c ha h i hi
  intro hw
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hk s).le)
  obtain ⟨j,rfl⟩ := ho g d
  exact probeDifference_wall hk a (V) g j hw (h g d _)

variable (a : Weight E₆ k) {m : ℕ} (f : Fin m → Weight E₆ (k+1))
  (e : a.integrableModule ⊗ (vector hk s).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
local notation "D" => probeDifference hk a (V) f

theorem known_wall (x : W) (hx : Known hk x) (hw : E₆.level x.val = k+1) :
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

theorem edge_nonpos (ha : Accurate a) (x : W) (hx : Known hk x) (i : Fin 27)
    (hi : x.degree = a.degree + step (s,i)) : RealNonpos ((D) x) := by
  by_cases hw : E₆.level x.val = k+1
  · exact ⟨0,le_rfl,(known_wall hk s a f x hx hw).trans Complex.ofReal_zero.symm⟩
  let c : L := ⟨x.val,by have := x.property; omega⟩
  exact probeDifference_nonpos hk a (V) f e c 1 ha (hx.1 c rfl)
    ((vector_edge hk s a c i hi).trans Nat.cast_one.symm) (vector_multiplicity hk s a (closedLabel c))

theorem edge_zero (ha : Accurate a) (x : W) (hx : Known hk x) (i : Fin 27)
    (hi : x.degree = a.degree + step (s,i)) (ho : ∃ j, f j = x) : (D) x = 0 := by
  by_cases hw : E₆.level x.val = k+1
  · exact known_wall hk s a f x hx hw
  let c : L := ⟨x.val,by have := x.property; omega⟩
  exact probeDifference_of_edge hk a (V) f e c ha (hx.1 c rfl)
    (vector_edge hk s a c i hi) (vector_multiplicity hk s a (closedLabel c)) ho

theorem reverse_zero (ha : Accurate a) (c : L) (hc : Accurate c) (h : Solved hk (!s) c)
    (j : Fin 27) (he : c.degree = a.degree + step (s,j)) :
    (D) (closedLabel c) = 0 := by
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk c (vector hk (!s))
    (Nat.add_le_add c.property (vector_level hk (!s)).le)
  have hv := vector_edge hk (!s) c a j
    (show a.degree = c.degree + step (!s,j) by rw [he,neg_step,add_neg_cancel_right])
  have hg := retract_of_probeDifference hk c (vector hk (!s)) g d a (hv ▸ one_ne_zero) (h g d _)
  have hu' := reverse_vector hk (!s) c a hg
  rw [Bool.not_not] at hu'
  obtain ⟨u,hu⟩ := hu'
  exact edge_zero hk s a f e ha _ (known_interior hk c hc) j he
    (occurs_of_nonzero hk a (V) f e c u hu)

end CatLib.WZW.TypeE6
