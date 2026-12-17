/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:25:49 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Order
public import CatLib.TwoCategory.StateSum.Pointed.Cycles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-! # Signed boundary under changes of vertex order

Swapping adjacent vertices in a simplex acts on a boundary cochain by
swapping and inverting exactly the tetrahedra that contain the pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Order
open scoped Classical
variable {V A : Type*} [CommGroup A] {C : Chain V} {c : Cell V} {x y : V}

def pull (x y : V) (F : Tet V → A) (t : Tet V) : A :=
  if t 0 = x ∧ t 1 = y then (F ![t 1, t 0, t 2, t 3])⁻¹
  else if t 1 = x ∧ t 2 = y then (F ![t 0, t 2, t 1, t 3])⁻¹
  else if t 2 = x ∧ t 3 = y then (F ![t 0, t 1, t 3, t 2])⁻¹
  else F t

private def read (F : Tet V → A) (v w x y : V) := F ![v,w,x,y]

omit [CommGroup A] in
private theorem expand (F : Tet V → A) (t : Tet V) :
    F t = read F (t 0) (t 1) (t 2) (t 3) := by
  unfold read
  apply congrArg F
  funext i
  fin_cases i <;> rfl

private def evaluate (F : Tet V → A) (c : Cell V) (i j k l : Fin 5) := read F (c.v i) (c.v j) (c.v k) (c.v l)

theorem differential_swap (F : Tet V → A) {i : Fin 4} (a : AtPair x y c i) :
    differential (pull x y F) c = (differential F (swap i c))⁻¹ := by
  unfold AtPair at a
  simp only [differential,pull,tetra,Function.comp_apply,a,expand F]
  let U := evaluate F c
  fin_cases i
  · change U 1 2 3 4 * (U 1 0 3 4)⁻¹ * (U 1 0 2 3)⁻¹ / (U 0 2 3 4 * (U 1 0 2 4)⁻¹) =
      (U 0 2 3 4 * U 1 0 3 4 * U 1 0 2 3 / (U 1 2 3 4 * U 1 0 2 4))⁻¹
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_inv]
    abel
  · change (U 2 1 3 4)⁻¹ * U 0 1 3 4 * (U 0 2 1 3)⁻¹ / (U 0 2 3 4 * (U 0 2 1 4)⁻¹) =
      (U 2 1 3 4 * U 0 2 3 4 * U 0 2 1 3 / (U 0 1 3 4 * U 0 2 1 4))⁻¹
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_inv]
    abel
  · change (U 1 3 2 4)⁻¹ * U 0 1 3 4 * (U 0 1 3 2)⁻¹ / ((U 0 3 2 4)⁻¹ * U 0 1 2 4) =
      (U 1 3 2 4 * U 0 1 2 4 * U 0 1 3 2 / (U 0 3 2 4 * U 0 1 3 4))⁻¹
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_inv]
    abel
  · change (U 1 2 4 3)⁻¹ * (U 0 1 4 3)⁻¹ * U 0 1 2 3 / ((U 0 2 4 3)⁻¹ * U 0 1 2 4) =
      (U 1 2 4 3 * U 0 1 4 3 * U 0 1 2 4 / (U 0 2 4 3 * U 0 1 2 3))⁻¹
    apply Additive.ofMul.injective
    simp only [ofMul_div,ofMul_mul,ofMul_inv]
    abel

/-- Boundary transport applies to every cochain with abelian coefficients. -/
theorem flux_reorder (F : Tet V → A) (a : Adjacent C x y) :
    flux F (C.map (reorder x y)) = flux (pull x y F) C := by
  rw [flux_product,flux_product,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp_apply,reorder]
  split
  · next h =>
    rw [differential_swap F h.choose_spec]
    change orient (!c.pos) _ = _
    rw [orient_not]
    cases c.pos <;> rfl
  · next h =>
    have e := (a c hc).resolve_left h
    simp [differential,pull,tetra,e]

/-- Cancellation survives a change of order, even for repeated vertices
away from the adjacent pair. -/
theorem closed_reorder (a : Adjacent C x y) (h : Closed C) :
    Closed (C.map (reorder x y)) := by
  apply (closed_iff_flux _).mpr
  intro F
  rw [flux_reorder F a,h.flux_one]

/-- Reversing the adjacent pair uses precisely the same two positions. -/
theorem AtPair.reverse {i : Fin 4} (a : AtPair x y c i) : AtPair y x (swap i c) i := by
  intro j k
  change c.v (Equiv.swap i.castSucc i.succ j) = y ∧
    c.v (Equiv.swap i.castSucc i.succ k) = x ↔ _
  rw [and_comm,a,and_comm]
  have h (l n) : Equiv.swap i.castSucc i.succ l = Equiv.swap i.castSucc i.succ n ↔ l = n :=
    (Equiv.swap i.castSucc i.succ).injective.eq_iff
  exact and_congr (by simpa using h j i.castSucc) (by simpa using h k i.succ)

theorem AtPair.reorder_eq {i : Fin 4} (a : AtPair x y c i) : reorder x y c = swap i c := by
  have e : ∃ j, AtPair x y c j := ⟨i,a⟩
  rw [reorder,dite_eq_left e]
  have h := (e.choose_spec i.castSucc i.succ).mp ((a _ _).mpr ⟨rfl,rfl⟩)
  rw [← Fin.succ_injective _ h.2]

private theorem absent (a : ∀ j l, ¬ (c.v j = x ∧ c.v l = y)) : reorder x y c = c := by
  apply dite_eq_right
  rintro ⟨i,h⟩
  exact a _ _ ((h _ _).mpr ⟨rfl,rfl⟩)

theorem Adjacent.reverse (a : Adjacent C x y) : Adjacent (C.map (reorder x y)) y x := by
  intro d hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hd
  rcases a c hc with ⟨i,h⟩ | h
  · rw [h.reorder_eq]
    exact Or.inl ⟨i,h.reverse⟩
  · rw [absent h]
    exact Or.inr fun i j e => h j i e.symm

/-- Undo a reordering by interchanging the two vertices again. -/
theorem Adjacent.involutive (a : Adjacent C x y) :
    (C.map (reorder x y)).map (reorder y x) = C := by
  rw [List.map_map]
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  intro c hc
  change reorder y x (reorder x y c) = c
  rcases a c hc with ⟨i,h⟩ | h
  · rw [h.reorder_eq,h.reverse.reorder_eq]
    simp [swap,Function.comp_def]
  · rw [absent h,absent (fun i j e => h j i e.symm)]

/-- Arbitrary compatible adjacent swaps preserve and reflect closedness. -/
theorem closed_reorder_iff (a : Adjacent C x y) :
    Closed (C.map (reorder x y)) ↔ Closed C := by
  refine ⟨fun h => ?_,closed_reorder a⟩
  simpa only [a.involutive] using closed_reorder a.reverse h

end CatLib.TwoCategory.StateSum.Order
