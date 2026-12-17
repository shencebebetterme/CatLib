/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:00:21 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBString
public import CatLib.Modular.WZW.TypeBExterior
public import CatLib.Modular.WZW.TypeBVectorClosure
public import CatLib.Modular.WZW.TypeBLevelOne
public import CatLib.Modular.WZW.TypeBFusion
public import CatLib.Modular.WZW.TypeDVectorClosure
public import CatLib.Modular.WZW.AlcoveOrthogonality

/-! # Odd orthogonal WZW categories

At levels at least two, the vector rule suffices for closure since products
of spin generators are already in the semisimple range. At level one the
central sign of the vector detects every first-wall label.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hk₂ : 2 ≤ k)
local notation "T" => B n hn
local notation "V" => vector hn hk

include hk₂ in
theorem vector_difference (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (x : Weight (T) (k+1)) : probeDifference hk a (V) f x = 0 :=
  difference_of_probes hn hk (vector_verlinde hn hk) (vector_character hn hk)
    (kernel_probe hn hk₂) (fundamental_characters hn hk₂) a f e x

include hk₂ in
theorem vector_wall (a : Weight (T) k) {m : ℕ} (f : Fin m → Weight (T) (k+1))
    (e : a.integrableModule ⊗ (V).integrableModule ≅ ⨁ fun i => (f i).closedModule hk)
    (i : Fin m) (hi : (T).level (f i).val = k+1) :
    (T).probeValue k ((f i).closedModule hk) 0 = 0 :=
  probeDifference_wall hk a (V) f i hi (vector_difference hn hk hk₂ a f e _)

theorem vector_edge (a c : Weight (T) k) (j : Bool × Fin n) (hj : c.degree = a.degree + step j) :
    (T).verlinde k (V) a c = 1 := by
  have hne : c ≠ a := by
    rintro rfl
    exact step_ne_zero j (left_eq_add.mp hj)
  exact (vector_verlinde hn hk a c hne).trans (ite_eq_left ⟨j,hj⟩)

include hk₂ in
theorem vector_retracts : VectorRetracts hn hk := by
  intro a c j hj
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (V)
    (Nat.add_le_add a.property (vector_level hn hk).le)
  apply retract_of_probeDifference hk a (V) f e c _ (vector_difference hn hk hk₂ a f e _)
  exact (vector_edge hn hk a c j hj) ▸ one_ne_zero

theorem closed (hn : 2 ≤ n) (k : ℕ) : ((B n hn).longestAction k).SurvivingClosed := by
  match k with
  | 0 => exact ((B n hn).longestAction 0).survivingClosed_zero
  | 1 => exact ((B n hn).longestAction 1).survivingClosed_one_of_firstWall (firstWall hn)
  | r+2 =>
    have hk : 1 ≤ r+2 := by omega
    have hk₂ : 2 ≤ r+2 := by omega
    exact survivingClosed_of_shifts hn hk _ hk₂ (fun a _ f e =>
      vector_wall hn hk hk₂ a f e) (vector_retracts hn hk hk₂)

@[instance_reducible] def modular (hn : 2 ≤ n) (k : ℕ) :
    ModularTensorCategory ℂ (closed hn k).Supported :=
  (closed hn k).modular

private theorem low_character (hl : k ≤ 1) (x : Weight (T) k) : x.HasAlcoveCharacter := by
  refine (Weight.fundamental_generates (T) k).induction
    (P := Weight.HasAlcoveCharacter) ?_ ?_ x
  · exact Weight.hasAlcoveCharacter_of_minuscule _ (by intro i; simp)
  rintro ⟨i,hi⟩ a b e _
  change Pi.single i 1 + a.val = b.val at e
  have ha : (T).level a.val = 0 := by
    have h := b.property
    rw [← e, level_add, level_single] at h
    have := (T).comark_pos i
    omega
  have eq : a.val = 0 := funext fun j =>
    Nat.eq_zero_of_le_zero (((T).coord_le_level a.val j).trans ha.le)
  rw [eq,add_zero] at e
  have hk : 1 ≤ k := ((T).comark_pos i).trans_le hi
  change Fin n at i
  by_cases h : i.val = 0
  · have e' : b = vector hn hk := Subtype.ext (e.symm.trans
      (congrArg (fun l : Fin n => Pi.single l 1) (Fin.ext h)))
    exact e'.symm ▸ vector_character hn hk
  have last : i = spinNode hn := by
    simp only [comark,rank] at hi
    apply Fin.ext
    have := spinNode_last hn
    split_ifs at hi <;> omega
  have e' : b = spin hn hk := Subtype.ext (e.symm.trans
    (congrArg (fun l : Fin n => Pi.single l 1) last))
  exact e'.symm ▸ (spin hn hk).hasAlcoveCharacter_of_minuscule (spin_minuscule hn hk)

theorem dimension (h : (T).LongestAction k) (x : Weight (T) k) : h.dimension x = (x.qdim : ℂ) := by
  by_cases hl : k ≤ 1
  · exact h.dimension_eq_qdim x (low_character hn hl x)
  have hk : 1 ≤ k := by omega
  have hk₂ : 2 ≤ k := by omega
  refine vector_induction hn hk (P := fun a => h.dimension a = (a.qdim : ℂ)) ?_
    (h.minuscule_dimension _ (by intro i; simp))
    (h.minuscule_dimension _ (spin_minuscule hn hk)) x
  intro a b j hj ha
  obtain ⟨_,f,⟨e⟩⟩ := Weight.tensor_decomposition_closed hk a (vector hn hk)
    (Nat.add_le_add a.property (vector_level hn hk).le)
  have eq := ratio_of_probeDifference hk a _ f e (vector_multiplicity hn hk) b
    (vector_edge hn hk a b j hj)
    (vector_difference hn hk hk₂ a f e _)
  rw [probeValue_dimension h, probeValue_dimension h, ha] at eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr a.qdim_pos.ne') eq

theorem characters (a : Weight (T) k) : a.HasAlcoveCharacter :=
  (closed hn k).characters (dimension hn _) a

end CatLib.WZW.TypeB
