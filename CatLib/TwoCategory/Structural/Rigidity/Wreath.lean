/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:25:51 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Conjugacy
public import CatLib.TwoCategory.Structural.Rigidity.Graded
public import CatLib.TwoCategory.Pointed.Binary
public import Mathlib.GroupTheory.SemidirectProduct

/-! # An obstructed index-two graded extension

On `G × G` put a nontrivial twist only on the first copy. It cannot
extend to `(G × G) ⋊ C₂` with the swap action. In particular the explicit
binary cup product gives an obstruction on a subgroup of order 16 in a
group of order 32, even though the group extension splits.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Rigidity
open Pointed Pointed.Pentagon
open scoped Classical

namespace Wreath
universe u
variable (G : Type u) [Group G]

/-- The nonidentity binary degree swaps the two factors. -/
def action : Bit →* MulAut (G × G) where
  toFun a := if a = 1 then 1 else MulEquiv.prodComm
  map_one' := by simp
  map_mul' a b := by
    by_cases ea : a = 1
    · simp [ea]
    by_cases eb : b = 1
    · simp [eb]
    have h : a * b = 1 := (by decide : ∀ a b : Bit, a ≠ 1 → b ≠ 1 → a * b = 1) a b ea eb
    simp only [h,ea,eb,ite_true,ite_false]
    rfl

abbrev Ambient := (G × G) ⋊[action G] Bit

def base : G × G →* Ambient G := SemidirectProduct.inl

theorem base_injective : Function.Injective (base G) := SemidirectProduct.inl_injective

/-- The ambient skeleton is strongly binary graded, with neutral group G × G. -/
theorem sequence : Sequence (base G) SemidirectProduct.rightHom :=
  ⟨base_injective G,SemidirectProduct.rightHom_surjective,
    SemidirectProduct.range_inl_eq_ker_rightHom⟩

theorem base_index_two : Nat.card (Ambient G) = Nat.card (G × G) * 2 := by
  rw [SemidirectProduct.card]
  congr 1
  rw [Nat.card_eq_fintype_card]
  decide

variable {G} {A : Type u} [CommGroup A]

/-- A nonzero class placed on just one factor gives a nonzero obstruction
to extending across the interchange of factors. -/
theorem obstructed (M : Model G A) (h : M.cocycle.cohomologyClass ≠ 0) :
    obstruction (base G) (restrict (MonoidHom.fst G G) M) ≠ 0 := by
  let x := MonoidHom.inr G G
  let y := MonoidHom.inl G G
  let b : Bit := Multiplicative.ofAdd 1
  let t : Ambient G := SemidirectProduct.inr b
  have e (a : G) : t * base G (y a) = base G (x a) * t := by
    have es : action G b (y a) = x a := by
      have ne : b ≠ 1 := by unfold b; decide
      change (if b = 1 then (1 : MulAut (G × G)) else MulEquiv.prodComm) (y a) = x a
      rw [ite_eq_right ne]
      rfl
    change t * base G (y a) = base G (x a) * t
    rw [← es]
    change t * base G (y a) = SemidirectProduct.inl (action G b (y a)) * t
    rw [SemidirectProduct.inl_aut,map_inv,inv_mul_cancel_right]
    rfl
  apply obstructed_by_conjugacy _ _ x y t e
  rw [restriction_apply,restriction_apply]
  have z : (pullback_cocycle (restrict (MonoidHom.fst G G) M).cocycle x).cohomologyClass = 0 := by
    apply (IsFourCocycle.cohomologyClass_eq_zero_iff _).mpr
    refine ⟨fun _ _ _ => 1,fun a b c d => ?_⟩
    change M.scalar 1 1 1 1 = _
    simp [M.normalized.one_left,fourCoboundary]
  rw [z]
  exact h

/-- The example with neutral group `C₂⁴` has order 32. -/
theorem order_example : Nat.card (Ambient Klein) = 32 := by
  rw [base_index_two,Nat.card_eq_fintype_card]
  decide

/-- The binary cup product gives an explicit example over any field of
characteristic zero in the small universe. -/
theorem klein_no_extension (k : Type) [Field k] [CharZero k] :
    ¬ Nonempty (Extension (base Klein) (restrict (MonoidHom.fst Klein Klein)
      (Model.twist (Binary.cocycle k) (Binary.normalized k)))) := by
  rw [extension_iff (base_injective Klein)]
  exact obstructed _ (Binary.twist_nontrivial k)

end Wreath
end CatLib.TwoCategory.Structural.Rigidity
