/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:36:09 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicGraph

/-! # The two-step crossing test in the dimension-nine category -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic.Table
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable {r : RibbonStructure C} (T : Table r)
local notation "a" => T.A
local notation "b" => T.B


def support : ℕ → List (Fin 6)
  | 0 => [0]
  | 1 => [3]
  | 2 => [0,2,4]
  | 3 => [1,2,3]
  | _+4 => [0,1,2,3,4,5]

private theorem transition (n : ℕ) (i : Fin 6) :
    i ∈ support (n+1) ↔ ∃ j, j ∈ support n ∧ i ∈ neighbors j := by
  have t : ∀ m : Fin 5, ∀ i : Fin 6,
      i ∈ support (m.val+1) ↔ ∃ j, j ∈ support m.val ∧ i ∈ neighbors j := by decide
  by_cases h : n < 4
  · exact t ⟨n,by omega⟩ i
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
  rw [add_comm 4]
  exact t 4 i

theorem occurs (n : ℕ) (i : Fin 6) :
    Occurs (tower (b 0).rep n) (T.vertex i) ↔ i ∈ support n := by
  classical
  induction n generalizing i with
  | zero =>
    let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
    rw [occurs_iff,tower,finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep]
    change 0 < (if T.vertex i = fusionUnitClass ℂ then (1:ℕ) else 0) ↔ i ∈ [0]
    rw [← show T.vertex 0 = fusionUnitClass ℂ from T.unit,Equiv.apply_eq_iff_eq]
    split <;> simp_all
  | succ n ih =>
    rw [occurs_iff,transition]
    change 0 < Module.finrank ℂ ((T.vertex i).rep ⟶
      (tensorRight (b 0).rep).obj (tower (b 0).rep n)) ↔ _
    rw [hom_finrank_map_eq_sum_simples,← Equiv.sum_comp T.vertex]
    simp_rw [← ih,← T.edge,Edge,occurs_iff]
    rw [Nat.pos_iff_ne_zero,Ne,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    simp only [Finset.mem_univ,forall_const,mul_eq_zero,Nat.pos_iff_ne_zero]
    push Not
    rfl

private def bad (z i j : Fin 6) : Prop :=
  ∀ l, l ∈ neighbors 3 → (exponent z + exponent i + 2) % 9 ≠ (exponent j * 2 + exponent l) % 9

private instance (z i j : Fin 6) : Decidable (bad z i j) := by unfold bad; infer_instance

private theorem test (n : ℕ) (i j k : Fin 6) (hi : i ∉ support n)
    (hj : j ∈ support (n+1)) (hk : k ∈ support (n+1)) (ej : i ∈ neighbors j)
    (ek : i ∈ neighbors k) (ne : j ≠ k) :
    ∃ z ∈ support n, j ∈ neighbors z ∧ k ∈ neighbors z ∧
      (∀ l ∈ neighbors z, i ∈ neighbors l → l = j ∨ l = k) ∧ (bad z i j ∨ bad z i k) := by
  have lt : n < 4 := by
    by_contra! h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm 4] at hi
    exact hi ((by decide : ∀ x : Fin 6, x ∈ [0,1,2,3,4,5]) i)
  have t : ∀ n : Fin 4, ∀ i j k : Fin 6, i ∉ support n.val → j ∈ support (n.val+1) →
      k ∈ support (n.val+1) → i ∈ neighbors j → i ∈ neighbors k → j ≠ k →
      ∃ z : Fin 6, z ∈ support n.val ∧ j ∈ neighbors z ∧ k ∈ neighbors z ∧
        (∀ l : Fin 6, l ∈ neighbors z → i ∈ neighbors l → l = j ∨ l = k) ∧
          (bad z i j ∨ bad z i k) := by decide
  exact t ⟨n,lt⟩ i j k hi hj hk ej ek ne

private theorem excludes {z i j : Fin 6} (h : bad z i j) :
    Excluded r (b 0) (T.vertex z) (T.vertex i) (T.vertex j) := by
  intro l hl _
  obtain ⟨l,rfl⟩ := T.vertex.surjective l
  have test := h l ((T.edge 3 l).mp hl)
  let w := twistScalar ℂ r (b 0)
  have red (n : ℕ) : w ^ (n%9) = w^n := by
    have e := congrArg (fun m : ℕ => w^m) (Nat.mod_add_div n 9)
    simpa only [pow_add,pow_mul,show w^9 = 1 from T.primitive.pow_eq_one,one_pow,mul_one] using e
  rw [T.twist,T.twist,T.twist,T.twist,← pow_add,← pow_add,← pow_mul,← pow_add]
  intro eq
  apply test
  apply T.primitive.pow_inj (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  exact (red _).trans (eq.trans (red _).symm)

theorem connected : Connected r (b 0) := by
  intro n i j k
  obtain ⟨i,rfl⟩ := T.vertex.surjective i
  obtain ⟨j,rfl⟩ := T.vertex.surjective j
  obtain ⟨k,rfl⟩ := T.vertex.surjective k
  rw [T.occurs,T.occurs,T.occurs,T.edge,T.edge,Ne,Equiv.apply_eq_iff_eq]
  intro hi hj hk ej ek ne
  obtain ⟨z,hz,p,q,paths,e⟩ := test n i j k hi hj hk ej ek ne
  refine ⟨T.vertex z,(T.occurs n z).mpr hz,(T.edge z j).mpr p,(T.edge z k).mpr q,?_,
    e.imp (T.excludes) (T.excludes)⟩
  intro l
  obtain ⟨l,rfl⟩ := T.vertex.surjective l
  rw [T.edge,T.edge,Equiv.apply_eq_iff_eq,Equiv.apply_eq_iff_eq]
  exact paths l

theorem covers (i : L) : Occurs (tower (b 0).rep 4) i := by
  obtain ⟨i,rfl⟩ := T.vertex.surjective i
  exact (T.occurs 4 i).mpr ((by decide : ∀ j : Fin 6, j ∈ support 4) i)

theorem selfDual : Nonempty ((b 0).rep ≅ (b 0).repᘁ) := by
  classical
  have h : fusionMultiplicity ℂ (b 0).rep (b 0).rep (a 0).rep = 1 := by
    exact (T.mult 3 0).trans (by decide)
  rw [T.unit] at h
  have e := fusionMultiplicity_unit ℂ (b 0) (b 0)
  rw [h] at e
  split at e
  · rename_i eq
    let : Simple ((b 0).repᘁ) := simple_rightDual ℂ _
    apply SimpleClass.of_eq_iff.mp
    rw [SimpleClass.of_rep]
    exact eq
  norm_num at e

theorem multiplicityFree (j i : L) : fusionMultiplicity ℂ j.rep (b 0).rep i.rep ≤ 1 := by
  obtain ⟨i,rfl⟩ := T.vertex.surjective i
  obtain ⟨j,rfl⟩ := T.vertex.surjective j
  rw [T.mult]
  split <;> decide

/-- Crossings and contractions suffice at every degree of the six-object tower. -/
theorem full [ExactPairing (b 0).rep (b 0).rep]
    (R : ∀ n, (tower (b 0).rep n ⟶ tower (b 0).rep n) → Prop)
    (h : ∀ n, Closed (R n))
    (up : ∀ n f, R n f → R (n+1) (f ▷ (b 0).rep))
    (cross : ∀ n, R (n+2) (ArtinBraid.lastCrossing (b 0).rep (tower (b 0).rep n)).hom)
    (cap : ∀ n, R (n+2) (contract (b 0).rep (tower (b 0).rep n)))
    (n : ℕ) (f : tower (b 0).rep n ⟶ tower (b 0).rep n) : R n f :=
  BraidTower.full T.separate T.multiplicityFree T.connected R h up cross cap n f

end CatLib.SmallGlobal.Cubic.Table
