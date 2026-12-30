/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:16:30 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.Blocks
public import CatLib.FusionCategory.Deformation.AssociatorEquivalence
public import CatLib.FusionCategory.FusionMultiplicity.Symbols
public import CatLib.FusionCategory.Deformation.AssociatorOrbit

/-! # Vertex actions fixing the multiplicity-six recoupling -/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev Gauge := (rules .six).VertexGauge ℂ
abbrev Symbol := Label → Label → Label → Label → Label → Label → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℂ

def entry : Symbol := fun a b c d x y i j k l =>
  (recoupling .six).F a b c d (x,i,j) (y,k,l)

def vertex (u : Gauge) (a b c : Label) : Matrix (Fin 6) (Fin 6) ℂ :=
  ((rules .six).vertexAction ℂ a b c u).val

def scalar (u : Gauge) (a b c : Label) : ℂ := vertex u a b c 0 0

def Fixes (u : Gauge) : Prop := u • recoupling .six = recoupling .six

variable {u : Gauge}

theorem Fixes.equation (h : Fixes u) (a b c d x y : Label) (i j k l : Fin 6) :
    ∑ p, ∑ q, vertex u a b x i p * vertex u x c d j q * entry a b c d x y p q k l =
    ∑ p, ∑ q, entry a b c d x y i j p q * (vertex u b c y p k * vertex u a y d q l) := by
  have eq := (recoupling .six).vertex_intertwines u a b c d x y
  rw [show u • recoupling .six = recoupling .six from h] at eq
  have w := congrFun (congrFun eq.symm (i,j)) (k,l)
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type] at w
  exact w

theorem fixes_of_equation
    (q : ∀ (a b c d x y : Label) (i j k l : Fin 6),
      ∑ p, ∑ q, vertex u a b x i p * vertex u x c d j q * entry a b c d x y p q k l =
      ∑ p, ∑ q, entry a b c d x y i j p q * (vertex u b c y p k * vertex u a y d q l)) :
    Fixes u := by
  apply Rules.Recoupling.ext
  intro a b c d
  ext x y
  have same (r s : Label) :
      (u • recoupling .six).forward a b c d r s =
      (recoupling .six).forward a b c d r s := by
    apply ((rules .six).rightGauge ℂ a b c d s u).isUnit.mul_right_cancel
    change _ * (((rules .six).vertexAction ℂ b c s u).val ⊗ₖ
      ((rules .six).vertexAction ℂ a s d u).val) = _
    rw [Rules.Recoupling.vertex_intertwines]
    ext ⟨i,j⟩ ⟨k,l⟩
    rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_prod_type]
    exact q a b c d r s i j k l
  exact congrFun (congrFun (same x.val.1 y.val.1) x.val.2) y.val.2

theorem vertex_inactive {a b c : Label} (i j : Fin 6) (h : rule .six a b c ≤ i.val) :
    vertex u a b c i j = if i = j then 1 else 0 :=
  VertexGauge.inactive u a b c i j (by change ¬decide (i.val < rule .six a b c); simp [h])

theorem vertex_inactive_col {a b c : Label} (i j : Fin 6) (h : rule .six a b c ≤ j.val) :
    vertex u a b c i j = if i = j then 1 else 0 := by
  by_cases ei : i = j
  · subst i
    exact vertex_inactive _ _ h
  have no : ¬ (rules .six).allows a b c j := by
    change ¬decide (j.val < rule .six a b c)
    simp [h]
  unfold vertex vertexAction
  split
  · change Slots.extend (fun r => (rules .six).allows a b c r) _ i j = _
    simp [Slots.extend,no,ei]
  · simp [ei]

theorem single_row {a b c : Label} (m : rule .six a b c ≤ 1) (j : Fin 6) :
    vertex u a b c 0 j = if j = 0 then scalar u a b c else 0 := by
  split
  · next e => subst j; rfl
  · next e => rw [vertex_inactive_col _ _ (by omega),ite_eq_right (Ne.symm e)]

theorem single_col {a b c : Label} (m : rule .six a b c ≤ 1) (j : Fin 6) :
    vertex u a b c j 0 = if j = 0 then scalar u a b c else 0 := by
  split
  · next e => subst j; rfl
  · next e => rw [vertex_inactive _ _ (by omega),ite_eq_right e]

theorem scalar_ne (u : Gauge) {a b c : Label} (m : rule .six a b c ≤ 1) :
    scalar u a b c ≠ 0 := by
  intro h
  have e := congrFun (congrFun ((rules .six).vertexAction ℂ a b c u).val_inv 0) 0
  let B : Matrix (Fin 6) (Fin 6) ℂ := ((rules .six).vertexAction ℂ a b c u).inv
  change (vertex u a b c * B) 0 0 =
    (1 : Matrix (Fin 6) (Fin 6) ℂ) 0 0 at e
  simp [Matrix.mul_apply,single_row m,h] at e

@[simp] theorem scalar_left (u : Gauge) (a b : Label) : scalar u 0 a b = 1 := by
  change ((rules .six).vertexAction ℂ (rules .six).unit a b u).val 0 0 = _
  rw [vertex_left,Units.val_one,Matrix.one_apply_eq]

@[simp] theorem scalar_right (u : Gauge) (a b : Label) : scalar u a 0 b = 1 := by
  change ((rules .six).vertexAction ℂ a (rules .six).unit b u).val 0 0 = _
  rw [vertex_right,Units.val_one,Matrix.one_apply_eq]

end CatLib.IzumiXu.Action
