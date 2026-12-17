/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:40:07 +08:00
-/
module

public import CatLib.Modular.WZW.ProbeReverse
public import CatLib.Modular.WZW.FundamentalSeparation
public import CatLib.Modular.WZW.TypeDSummand
public import CatLib.Modular.WZW.TypeDReverse
public import CatLib.Modular.WZW.TypeDInduction
public import CatLib.Modular.WZW.TypeDKernelShift

/-! # Vector strings and the two end coordinates in type D

The reciprocal pairs of letters detect every shift that changes their
sum. An undetected shift must reflect the first or the last coordinate.
There is at most one such shift at each end. Fundamental characters
distinguish any two remaining labels, including on the first wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 4 ≤ n) (hk : 1 ≤ k)
local notation "T" => D n hn
local notation "V" => vector hn hk
local notation "L" => Weight (T) k
local notation "W" => Weight (T) (k+1)

theorem vector_support (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (hx : probeDifference hk a (V) f x ≠ 0) :
    ∃ j, x.degree = a.degree + step j := by
  rcases probeDifference_support hk a (V) f x hx with ⟨i,rfl⟩ | ⟨c,rfl,hc⟩
  · exact vector_summand hn hk a _ _ (closed_inclusion_ne_zero hk a (V) f e i)
  rw [vector_verlinde hn hk] at hc
  by_contra he
  exact hc (ite_eq_right he)

theorem negative_interior (a : L) (x : W) (j : Fin n)
    (he : x.degree = a.degree + (-eps j)) :
    ∃ c : L, closedLabel c = x ∧ c.val j < a.val j ∧ a.degree = c.degree + eps j := by
  have h : a.degree = x.degree + eps j := by rw [he, neg_add_cancel_right]
  have lt : x.val j < a.val j := by
    have e := congrFun h j
    simp only [Weight.degree, Pi.add_apply, eps] at e
    split_ifs at e <;> omega
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have z := doubled_first hn a.degree p q rfl rfl
  rw [h, map_add, map_add, doubled_eps hn, doubled_eps hn,
    add_add_add_comm, doubled_first hn x.degree p q rfl rfl, ← h] at z
  have ha : (T).signedLevel a.degree = ((T).level a.val : ℤ) := (T).signedLevel_cast _
  have hx : (T).signedLevel x.degree = ((T).level x.val : ℤ) := (T).signedLevel_cast _
  rw [ha, hx] at z
  have le : (T).level x.val ≤ k := by
    have := a.property
    split_ifs at z <;> omega
  exact ⟨⟨x.val,le⟩,rfl,lt,h⟩

/-- One orientation of a signed string, away from shifts preserving the reciprocal pair. -/
def PositiveStep (a : L) (j : Fin n) : Prop :=
  ∀ {m : ℕ} (f : Fin m → W)
    (_ : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W), x.degree = a.degree + eps j → y hn k x.val j ≠ y hn k a.val j →
      probeDifference hk a (V) f x = 0

theorem negative_step (a : L) (j : Fin n)
    (ih : ∀ c : L, c.val j < a.val j → PositiveStep hn hk c j)
    {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) (he : x.degree = a.degree + (-eps j)) (ne : y hn k x.val j ≠ y hn k a.val j) :
    probeDifference hk a (V) f x = 0 := by
  obtain ⟨c,rfl,lt,hc⟩ := negative_interior hn a x j he
  obtain ⟨_,g,⟨d⟩⟩ := Weight.tensor_decomposition_closed hk c (V)
    (Nat.add_le_add c.property (vector_level hn hk).le)
  exact reverse_difference hk c (V) a (multiplicityFree_minuscule hk _ (vector_minuscule hn hk))
    ((vector_verlinde hn hk c a).trans (ite_eq_left ⟨(true,j),hc⟩))
    ((vector_verlinde hn hk a c).trans (ite_eq_left ⟨(false,j),he⟩))
    (reverse_vector hn hk c a) g d (ih c lt g d (closedLabel a) hc ne.symm) f e

variable (hp : ∀ z : ℂ, (fun b => kernel hn k b z) ∈ (D n hn).probeSpace k)

include hp in
theorem positive_step (a : L) (j : Fin n) : PositiveStep hn hk a j := by
  induction a using WellFounded.induction (measure (fun b : L => b.val j)).wf with
  | h a ih =>
    intro m f e x hx ne
    refine isolate_probe hk a (V) f e
      ((V).hasAlcoveCharacter_of_minuscule (vector_minuscule hn hk)) x
      (hp (-1 / letter hn k a.val j))
      ((kernel_shift_iff hn k a x.val j (true,j) hx).mpr ⟨rfl,ne⟩) ?_
    intro u hu h
    obtain ⟨⟨s,i⟩,hi⟩ := vector_support hn hk a f e u hu
    obtain ⟨eq,he⟩ := (kernel_shift_iff hn k a u.val j (s,i) hi).mp h
    change j = i at eq
    subst i
    cases s with
    | true => exact Weight.degree_injective (hi.trans hx.symm)
    | false => exact (hu (negative_step hn hk a j ih f e u hi he)).elim

/-- A shift at which a fixed endpoint reaches the reflection midpoint. -/
def EndShift (a : L) (p : Fin n → Prop) (z : ℤ) (x : W) : Prop :=
  ∃ j : Bool × Fin n, x.degree = a.degree + step j ∧ p j.2 ∧
    position hn a.val j.2 + (if j.1 then 1 else -1) = z

theorem endShift_unique (a : L) (p : Fin n → Prop) (h : ∀ i j, p i → p j → i = j)
    (z : ℤ) (x u : W) (hx : EndShift hn a p z x) (hu : EndShift hn a p z u) : x = u := by
  obtain ⟨⟨s,i⟩,hi,pi,si⟩ := hx
  obtain ⟨⟨r,j⟩,hj,pj,rj⟩ := hu
  obtain rfl := h i j pi pj
  have : s = r := by
    cases s <;> cases r <;> simp at si rj ⊢ <;> omega
  subst r
  exact Weight.degree_injective (hi.trans hj.symm)

include hp in
theorem difference_of_probes
    (hf : ∀ i, ∃ c : L, c.val = Pi.single i 1 ∧ c.HasAlcoveCharacter)
    (a : L) {m : ℕ} (f : Fin m → W)
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : W) : probeDifference hk a (V) f x = 0 := by
  apply (T).difference_eq_zero_of_two k hk hf a (V)
    ((V).hasAlcoveCharacter_of_minuscule (vector_minuscule hn hk)) f e
    (EndShift hn a (fun i => i.val+1 = n) 0)
    (EndShift hn a (fun i => i.val = 0) ((T).shiftedLevel k)) _
    (endShift_unique hn a _ (fun i j hi hj => Fin.ext (by omega)) _)
    (endShift_unique hn a _ (fun i j hi hj => Fin.ext (by omega)) _)
  intro u hu
  obtain ⟨j,hj⟩ := vector_support hn hk a f e u hu
  have eq : y hn k u.val j.2 = y hn k a.val j.2 := by
    by_contra ne
    rcases j with ⟨_ | _,i⟩
    · exact hu (negative_step hn hk a i (fun c _ => positive_step hn hk hp c i) f e u hj ne)
    · exact hu (positive_step hn hk hp a i f e u hj ne)
  rcases (y_shift_eq_iff hn k a u.val j hj).mp eq with h|h
  · exact Or.inl ⟨j,hj,h⟩
  · exact Or.inr ⟨j,hj,h⟩

end CatLib.WZW.TypeD
