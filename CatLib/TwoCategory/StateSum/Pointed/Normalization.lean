/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:00:09 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Pachner
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp

/-! # Vertex normalization

Prove that the fixed-pool formulation equals the sum over ordinary
edge colorings divided by the order of the gauge group of the active
vertices. More generally, the comparison preserves every observable
which depends only on actual edges.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {V G : Type*} [Group G] (C : Chain V)

/-- A usual coloring has no degrees of freedom outside the complex. -/
abbrev Ordinary (C : Chain V) (G : Type*) [Group G] :=
  {g : Color C G // ∀ x, g.val x x = 1}

abbrev Active (C : Chain V) := {x : V // Edge C x x}
abbrev Spare (C : Chain V) := {x : V // ¬ Edge C x x}

def install (g : Color C G) (s : Spare C → G) : Color C G where
  val x y := if h : ¬ Edge C x x then (if x = y then s ⟨x,h⟩ else 1) else g.val x y
  property := by
    constructor
    · intro c hc i j l
      simp [Edge.of_mem hc]
      exact g.property.flat c hc i j l
    · intro x y ne m
      split
      · rfl
      · exact g.property.outside x y ne m

theorem install_edge (g : Color C G) (s : Spare C → G) (x y : V) (h : Edge C x y) :
    (install C g s).val x y = g.val x y := by
  simp [install,h.left]

def ordinary (g : Color C G) : Ordinary C G :=
  ⟨install C g 1,fun x => by
    by_cases h : Edge C x x
    · rw [install_edge _ _ _ _ _ h,g.property.flat.loop h]
    · simp [install,h]⟩

/-- The inactive coordinates are independent copies of the gauge group. -/
def separate : Color C G ≃ Ordinary C G × (Spare C → G) where
  toFun g := (ordinary C g, fun x => g.val x x)
  invFun p := install C p.1.val p.2
  left_inv g := by
    apply Subtype.ext
    funext x y
    by_cases a : Edge C x x
    · simp [ordinary,install,a]
    by_cases b : x = y
    · subst y
      simp [install,a]
    · have h := g.property.outside x y b (fun e => a e.left)
      simp [install,a,b,h]
  right_inv := by
    rintro ⟨g,s⟩
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext x y
      by_cases a : Edge C x x
      · simp [ordinary,install,a]
      by_cases b : x = y
      · subst y
        simp [ordinary,install,a,g.property]
      · have h := g.val.property.outside x y b (fun e => a e.left)
        simp [ordinary,install,a,h]
    · funext x
      simp [install,x.property]

variable [Fintype V] [Fintype G] {k : Type*} [Field k]

/-- Observable version, before dividing by the size of the vertex group. -/
theorem sum_separate (F : FieldData V G → k)
    (congr : ∀ g l, (∀ x y, Edge C x y → g x y = l x y) → F g = F l) :
    (∑ g : Color C G, F g.val) =
      (Fintype.card G : k) ^ Fintype.card (Spare C) *
        ∑ g : Ordinary C G, F g.val.val := by
  rw [← Equiv.sum_comp (separate (G := G) C).symm, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  change (∑ s : Spare C → G, F (install C g.val s).val) = _
  simp_rw [fun s => congr _ _ (install_edge C g.val s)]
  simp [nsmul_eq_mul]

theorem normalization [CharZero k] (M : Model G kˣ) :
    Z M C = ((Fintype.card G : k) ^ Fintype.card (Active C))⁻¹ *
      ∑ g : Ordinary C G, (amplitude M C g.val.val).val := by
  unfold Z
  rw [sum_separate C (fun g => (amplitude M C g).val)
    (fun _ _ e => congrArg Units.val (amplitude_congr M e))]
  have eq : Fintype.card V = Fintype.card (Active C) + Fintype.card (Spare C) := by
    unfold Active Spare
    rw [Fintype.card_subtype_compl, Nat.add_sub_of_le (Fintype.card_subtype_le _)]
  rw [eq,pow_add,← mul_assoc,mul_inv]
  have ne : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [mul_assoc (_⁻¹) (_⁻¹),inv_mul_cancel₀ (pow_ne_zero _ ne),mul_one]

theorem untwisted (k : Type*) [Field k] [CharZero k] (G : Type*) [Group G] [Fintype G] :
    Z (Model.trivial G kˣ) C = (Fintype.card (Ordinary C G) : k) /
      (Fintype.card G : k) ^ Fintype.card (Active C) := by
  have h (g : FieldData V G) (c : Cell V) : weight (Model.trivial G kˣ) g c = 1 := by
    change orient c.pos (1 : kˣ) = 1
    simp [orient]
  have p (g : FieldData V G) (D : Chain V) : amplitude (Model.trivial G kˣ) D g = 1 := by
    unfold amplitude
    induction D with
    | nil => rfl
    | cons c D ih => rw [List.map_cons,List.prod_cons,h,one_mul,ih]
  rw [normalization]
  simp [p,div_eq_mul_inv,mul_comm]

end CatLib.TwoCategory.StateSum
