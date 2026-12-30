/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:45:50 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Graph
public import CatLib.FusionCategory.Connection.EdgeGauge
public import CatLib.FusionCategory.Connection.AdjunctionFrame

/-! # The self-pairing loop determines all edge weights -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


open Connection

private theorem graph_ratios (r : Vertex → Vertex → ℂ) {a : ℂ}
    (row : ∀ x, ∑ y, r x y = a) (off : ∀ x y, ¬ Edge x y → r x y = 0)
    (back : ∀ x y, Edge x y → r x y * r y x = 1)
    (loop : ∀ x, Edge x x → r x x = 1) :
    ∃ p : Parameter, p.a = a ∧ ∀ x y, Edge x y → r x y = p.d y / p.d x := by
  have u := row 0
  have v := row 1
  have w := row 2
  have t := row 3
  rw [Fin.sum_univ_four,off 0 0 (by decide),off 0 2 (by decide),off 0 3 (by decide),
    zero_add,add_zero,add_zero] at u
  rw [Fin.sum_univ_four,off 1 1 (by decide),off 1 2 (by decide),add_zero,add_zero] at v
  rw [Fin.sum_univ_four,off 2 0 (by decide),off 2 1 (by decide),loop 2 (by decide),
    zero_add,zero_add] at w
  rw [Fin.sum_univ_four,off 3 0 (by decide),loop 3 (by decide),zero_add] at t
  have e := back 0 1 (by decide)
  have f := back 1 3 (by decide)
  have g := back 2 3 (by decide)
  rw [u] at e
  have na : a ≠ 0 := left_ne_zero_of_mul_eq_one e
  have k : a * r 1 3 = a^2 - 1 := by linear_combination a * v - e
  have l : (a^2 - 1) * r 3 1 = a := by rw [← k,mul_assoc,f,mul_one]
  have m : (a^2 - 1) * r 3 2 = a + 1 := by
    have d : a^2 - 1 = (a + 1) * r 2 3 := by linear_combination -(a+1) * w
    rw [d,mul_assoc,g,mul_one]
  have sq : a^2 = a + 3 := by
    apply mul_left_cancel₀ na
    linear_combination l + m - (a^2 - 1) * t
  let p : Parameter := ⟨a,sq⟩
  have rt (x y : Vertex) (h : Edge x y) (b : r x y = p.d y / p.d x) :
      r y x = p.d x / p.d y := by
    apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (back x y h))
    rw [back x y h,b,div_mul_div_cancel₀ (p.d_ne _),div_self (p.d_ne _)]
  have m01 : r 0 1 = p.d 1 / p.d 0 := by rw [u]; exact (div_one a).symm
  have m13 : r 1 3 = p.d 3 / p.d 1 := by
    apply (eq_div_iff na).mpr
    change r 1 3 * a = a + 2
    linear_combination k + sq
  have m23 : r 2 3 = p.d 3 / p.d 2 := by
    apply (eq_div_iff p.b_ne).mpr
    change r 2 3 * (a+1) = a + 2
    linear_combination (a+1)*w + sq
  refine ⟨p,rfl,?_⟩
  intro x y h
  fin_cases x <;> fin_cases y <;> first
    | exfalso; revert h; decide
    | exact m01
    | exact m13
    | exact m23
    | exact rt 0 1 (by decide) m01
    | exact rt 1 3 (by decide) m13
    | exact rt 2 3 (by decide) m23
    | exact (loop _ h).trans (div_self (p.d_ne _)).symm

local notation "m" => fun x y => Model.haagerupH1.table x 1 y

theorem edge_iff : ∀ x y, Edge x y ↔ m x y ≠ 0 := by decide +kernel

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C]
    {V : Vertex → C} {X : C ⥤ C} [X.Linear ℂ]
    (b : Basis ℂ V) {a : X ⊣ X}

/-- A self-adjoint translation on this graph automatically has one of
the two conjugate loop values. Both are allowed by this calculation. -/
theorem normalize_edges {δ : ℂ} (M : Semisimple.AdjunctionFrame V m X a δ) :
    ∃ p : Parameter, p.a = δ ∧ ∃ H : Vertical V X Edge, H.Normalized b a p.d := by
  let r (x y : Vertex) := if m x y ≠ 0 then (M.z x y : ℂ) / M.z y x else 0
  have on (x y : Vertex) (e : Edge x y) : r x y = (M.z x y : ℂ) / M.z y x :=
    ite_eq_left ((edge_iff x y).mp e)
  obtain ⟨p,t,v⟩ := graph_ratios r
    (fun x => by simpa only [Finset.sum_filter,r] using M.row x)
    (fun x y e => ite_eq_right ((edge_iff x y).not.mp e))
    (fun x y e => by
      rw [on x y e,on y x (swap e),div_mul_div_cancel₀ (Units.ne_zero _),div_self (Units.ne_zero _)])
    (fun x e => by rw [on x x e,div_self (Units.ne_zero _)])
  refine ⟨p,t,(ofAdjunctionFrame M edge_iff).normalize b a p.d swap p.d_ne ?_⟩
  intro x y e
  rw [frame_ratio b M edge_iff x y e (swap e),← on x y e,v x y e]

end CatLib.RankFour.HaagerupH1
