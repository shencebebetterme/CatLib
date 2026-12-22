/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:34:19 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.NinthRoot
public import CatLib.FusionCategory.Braid.Tower.Fullness

/-! # The six-vertex fusion graph for the dimension-nine generator -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic.Table
open CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
variable {r : RibbonStructure C} (T : Table r)
local notation "a" => T.A
local notation "b" => T.B
local notation "q" => T.q
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r

omit [Fintype L] in
private theorem qa (j : Fin 3) : q (j+2) * q j = q (j+2) - 1 := by
  simpa only [show j+2+1 = j by omega] using T.q_product (j+2)

theorem first (v : L → ℂ) :
    ∑ m : L, (fusionMultiplicity ℂ (a 1).rep (b 0).rep m.rep : ℂ) * v m =
      v (a 1) + v (a 2) + v (b 1) + v (b 2) := by
  have h (k) : S (a 1) k * S (b 0) k =
      (∑ c, S (![a 1,a 2,b 1,b 2] c) k) * d k := by
    rw [Fin.sum_univ_four]
    change _ = (S (a 1) k + S (a 2) k + S (b 1) k + S (b 2) k) * d k
    obtain ⟨j,rfl⟩ := T.bij.2 k
    cases j with
    | inl j =>
      simp only [Sum.elim_inl,sMatrix_swap r (b 0) (a j),sMatrix_swap r (b 1) (a j),
        sMatrix_swap r (b 2) (a j),T.ab,T.da,T.aa,show sign 1 = -1 by rfl,
        show sign 2 = 1 by rfl,add_zero]
      linear_combination -(sign j)^2 * T.q_shift j
    | inr j =>
      simp only [Sum.elim_inr,T.bb,T.db,T.ab,show sign 1 = -1 by rfl,show sign 2 = 1 by rfl,
        add_comm 1 j,add_comm 2 j]
      linear_combination T.q_product j - T.qa j - T.q_shift j
  simpa [Fin.sum_univ_four] using expansion T.modular (a 1) (b 0) ![a 1,a 2,b 1,b 2] h v

theorem second (v : L → ℂ) :
    ∑ m : L, (fusionMultiplicity ℂ (a 2).rep (b 0).rep m.rep : ℂ) * v m =
      v (a 1) + v (a 2) + v (b 0) := by
  have h (k) : S (a 2) k * S (b 0) k =
      (∑ c, S (![a 1,a 2,b 0] c) k) * d k := by
    rw [Fin.sum_univ_three]
    change _ = (S (a 1) k + S (a 2) k + S (b 0) k) * d k
    obtain ⟨j,rfl⟩ := T.bij.2 k
    cases j with
    | inl j =>
      simp only [Sum.elim_inl,sMatrix_swap r (b 0) (a j),T.ab,T.da,T.aa,
        show sign 1 = -1 by rfl,show sign 2 = 1 by rfl]
      ring
    | inr j =>
      simp only [Sum.elim_inr,T.bb,T.db,T.ab,show sign 1 = -1 by rfl,show sign 2 = 1 by rfl,
        add_comm 1 j,add_comm 2 j]
      linear_combination T.q_product j - T.qa j
  simpa [Fin.sum_univ_three] using expansion T.modular (a 2) (b 0) ![a 1,a 2,b 0] h v

def vertex : Fin 6 ≃ SimpleClass C :=
  (finSumFinEquiv (m:=3) (n:=3)).symm.trans (Equiv.ofBijective _ T.bij)

def neighbors : Fin 6 → List (Fin 6) := ![[3],[1,2,4,5],[1,2,3],[0,2,4],[1,3],[1,5]]

theorem row (j : Fin 6) (v : SimpleClass C → ℂ) :
    ∑ m : L, (fusionMultiplicity ℂ (T.vertex j).rep (b 0).rep m.rep : ℂ) * v m =
      ((neighbors j).map fun i => v (T.vertex i)).sum := by
  fin_cases j
  · have h (k) : S (a 0) k * S (b 0) k =
        (∑ c, S (![b 0] c) k) * d k := by
      simp [T.unit,sMatrix_vacuum_over,mul_comm]
    have e := expansion T.modular (a 0) (b 0) ![b 0] h v
    exact (show ∑ m : L, (fusionMultiplicity ℂ (a 0).rep (b 0).rep m.rep : ℂ) * v m =
      ([v (b 0)] : List ℂ).sum by simpa using e)
  · exact (T.first v).trans (show _ = ([v (a 1),v (a 2),v (b 1),v (b 2)] : List ℂ).sum by
      simp [add_assoc])
  · exact (T.second v).trans (show _ = ([v (a 1),v (a 2),v (b 0)] : List ℂ).sum by
      simp [add_assoc])
  · have e := T.square 0 v
    rw [← T.unit] at e
    exact e.trans (show _ = ([v (a 0),v (a 2),v (b 1)] : List ℂ).sum by simp [add_assoc])
  · change ∑ m : L, (fusionMultiplicity ℂ (b 1).rep (b 0).rep m.rep : ℂ) * v m = _
    have h (m : L) : fusionMultiplicity ℂ (b 1).rep (b 0).rep m.rep =
        fusionMultiplicity ℂ (b 0).rep (b 1).rep m.rep :=
      (Linear.homCongr ℂ (Iso.refl _) (β_ (b 1).rep (b 0).rep)).finrank_eq
    simp_rw [h]
    exact (T.pair 0 v).trans (show _ = ([v (a 1),v (b 0)] : List ℂ).sum by simp)
  exact (T.pair 2 v).trans (show _ = ([v (a 1),v (b 2)] : List ℂ).sum by simp)

theorem mult (j i : Fin 6) :
    fusionMultiplicity ℂ (T.vertex j).rep (b 0).rep (T.vertex i).rep =
      if i ∈ neighbors j then 1 else 0 := by
  have e := T.row j (fun m => if m = T.vertex i then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    Equiv.apply_eq_iff_eq] at e
  have test : ∀ j i : Fin 6, ((neighbors j).map fun l => if l = i then (1:ℕ) else 0).sum =
      if i ∈ neighbors j then 1 else 0 := by decide
  apply Nat.cast_injective (R:=ℂ)
  rw [e,← test]
  simp [Nat.cast_list_sum,Function.comp_def,apply_ite]

theorem edge (j i : Fin 6) : Edge (b 0).rep (T.vertex j) (T.vertex i) ↔ i ∈ neighbors j := by
  rw [Edge,occurs_iff]
  change 0 < fusionMultiplicity ℂ (T.vertex j).rep (b 0).rep (T.vertex i).rep ↔ _
  rw [T.mult]
  split <;> simp_all

def exponent : Fin 6 → ℕ := ![0,3,6,1,7,4]

theorem twist (i : Fin 6) : twistScalar ℂ r (T.vertex i) =
    twistScalar ℂ r (b 0) ^ exponent i := by
  obtain ⟨e0,e1,e2,e4,e5⟩ := T.twists
  fin_cases i
  · exact e0.trans (pow_zero _).symm
  · exact e1
  · exact e2
  · exact (pow_one _).symm
  · exact e4
  exact e5

include T in
theorem separate : Function.Injective (twistScalar ℂ r) := by
  intro i j
  obtain ⟨i,rfl⟩ := T.vertex.surjective i
  obtain ⟨j,rfl⟩ := T.vertex.surjective j
  rw [T.twist,T.twist]
  have lt : ∀ i, exponent i < 9 := by decide
  have inj : ∀ i j, exponent i = exponent j → i = j := by decide
  exact fun h => congrArg T.vertex (inj i j (T.primitive.pow_inj (lt i) (lt j) h))

end CatLib.SmallGlobal.Cubic.Table
