/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:16:04 +08:00
-/
module

public import CatLib.GroupTheory.OrbitProjection

/-! # Forgetful maps from equivalence classes with labels

Reindexing need only satisfy the action laws up to marked equivalence.
The construction restricts to every predicate stable under reindexing,
without imposing a choice of representatives of equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib

/-- A relation on marked objects, together with a change of marking that
generates exactly the given coarser equivalence relation. -/
structure MarkingFamily (G : Type*) [Group G] {X : Type*} (s : Setoid X) where
  marked : Setoid X
  change : X → G → X
  change_congr : ∀ x y g, marked.r x y → marked.r (change x g) (change y g)
  change_one : ∀ x, marked.r (change x 1) x
  change_mul : ∀ x g h, marked.r (change x (g * h)) (change (change x h) g)
  forget_iff : ∀ x y, s.r x y ↔ ∃ g, marked.r (change x g) y

namespace MarkingFamily
variable {G : Type*} [Group G] {X : Type*} {s : Setoid X} (M : MarkingFamily G s)

/-- Restrict the same markings to a subfamily closed under reindexing. -/
def restrict (p : X → Prop) (stable : ∀ x g, p x → p (M.change x g)) :
    MarkingFamily G (Setoid.comap (Subtype.val : Subtype p → X) s) where
  marked := Setoid.comap Subtype.val M.marked
  change x g := ⟨M.change x.val g,stable x.val g x.property⟩
  change_congr x y g := M.change_congr x.val y.val g
  change_one x := M.change_one x.val
  change_mul x := M.change_mul x.val
  forget_iff x y := M.forget_iff x.val y.val

/-- Changing the marking descends to the finer quotient. -/
instance action : MulAction G (Quotient M.marked) where
  smul g := Quotient.map (fun x => M.change x g) (fun x y => M.change_congr x y g)
  one_smul x := Quotient.inductionOn x fun a => Quotient.sound (M.change_one a)
  mul_smul g h x := Quotient.inductionOn x fun a => Quotient.sound (M.change_mul a g h)

theorem smul_mk (g : G) (x : X) :
    g • Quotient.mk M.marked x = Quotient.mk _ (M.change x g) := rfl

theorem mem_stabilizer_iff (x : X) (g : G) :
    g ∈ MulAction.stabilizer G (Quotient.mk M.marked x) ↔ M.marked.r (M.change x g) x :=
  Quotient.eq

/-- Drop the marking on the same representative. -/
def forget : Quotient M.marked → Quotient s :=
  Quotient.map id fun x y e => (M.forget_iff x y).mpr ⟨1,M.marked.trans (M.change_one x) e⟩

@[simp] theorem forget_mk (x : X) :
    M.forget (Quotient.mk _ x) = Quotient.mk _ x := rfl

theorem projection : IsOrbitProjection G M.forget where
  surjective x := Quotient.inductionOn x fun a => ⟨Quotient.mk _ a,rfl⟩
  eq_iff x y := by
    induction x,y using Quotient.inductionOn₂ with
    | _ a b =>
      rw [forget_mk,forget_mk,Quotient.eq,M.forget_iff]
      exact exists_congr fun g => (Quotient.eq (r := M.marked) (x := M.change a g) (y := b)).symm

theorem forget_injective_iff :
    Function.Injective M.forget ↔ ∀ x g, M.marked.r (M.change x g) x := by
  rw [M.projection.injective_iff]
  constructor
  · exact fun h x g => (M.mem_stabilizer_iff x g).mp (h (Quotient.mk _ x) g)
  · intro h x
    exact Quotient.inductionOn x fun a g => (M.mem_stabilizer_iff a g).mpr (h a g)

end MarkingFamily
end CatLib
