/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:12:40 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Ordered.Action

/-! # Higher Eilenberg–Watts in a locally discrete Gray monoid

An external right module functor on the category of internal left
modules is tensoring on the left by its value at the regular module.
No commutativity of multiplication is needed. The equivalence is an
order isomorphism, so it accounts for transformations as well.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray.Ordered
open CategoryTheory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false
variable {P : Type*} [PartialOrder P] [Monoid P] [MulLeftMono P] [MulRightMono P]
    {X Y Z W : Type*} [PartialOrder X] [PartialOrder Y] [PartialOrder Z] [PartialOrder W]
    {a b c d : P}

variable {S : Gray.Algebra (gray P) ⟨a⟩} {T : Gray.Algebra (gray P) ⟨b⟩}
    {U : Gray.Algebra (gray P) ⟨c⟩} {V : Gray.Algebra (gray P) ⟨d⟩}

open RightAction

/-- A 1-cell from `S` to `T` has a left `T`-action and a right `S`-action.
The actions are unique when they exist, and commute by associativity. -/
abbrev Bimodule (_S : Gray.Algebra (gray P) ⟨a⟩) (_T : Gray.Algebra (gray P) ⟨b⟩) :=
  {x : P // b * x = x ∧ x * a = x}

/-- The underlying left module. -/
def leftModule (x : Bimodule S T) : Module T := ⟨x.val, action T x.property.1.le⟩

/-- Evaluate a right module functor at the regular left module. -/
def evaluate (F : (modules S).Maps (modules T)) : Bimodule S T :=
  ⟨(F.val (regular S)).obj, fixed _, by
    have e : (modules S).act (regular S) a = regular S := cyclic S (regular S)
    exact congrArg Module.obj ((F.property (regular S) a).symm.trans (congrArg F.val e))⟩

/-- Tensoring with a bimodule acts by left multiplication. -/
def tensorWith (x : Bimodule S T) : (modules S).Maps (modules T) :=
  ⟨{ toFun := fun M => (modules T).act (leftModule x) M.obj
     monotone' := fun _ _ h => mul_le_mul' (le_refl x.val) h },
    fun M p => module_ext (mul_assoc x.val M.obj p).symm⟩

@[simp] theorem tensorWith_obj (x : Bimodule S T) (M : Module S) :
    ((tensorWith x).val M).obj = x.val * M.obj := rfl

@[simp] theorem evaluate_tensorWith (x : Bimodule S T) :
    evaluate (tensorWith x) = x := Subtype.ext x.property.2

/-- The density calculation. Every object is a translate of the regular module. -/
@[simp] theorem tensorWith_evaluate (F : (modules S).Maps (modules T)) :
    tensorWith (evaluate F) = F := by
  apply Subtype.ext
  apply OrderHom.ext
  funext M
  exact (F.property (regular S) M.obj).symm.trans (congrArg F.val (cyclic S M))

/-- Evaluation and tensoring are inverse, including the order on transformations. -/
def eilenbergWatts (S : Gray.Algebra (gray P) ⟨a⟩) (T : Gray.Algebra (gray P) ⟨b⟩) :
    (modules S).Maps (modules T) ≃o Bimodule S T where
  toFun := evaluate
  invFun := tensorWith
  left_inv := tensorWith_evaluate
  right_inv := evaluate_tensorWith
  map_rel_iff' := by
    intro F G
    constructor
    · intro h
      have e : tensorWith (evaluate F) ≤ tensorWith (evaluate G) :=
        fun M => mul_le_mul' h (le_refl M.obj)
      simpa only [tensorWith_evaluate] using e
    · exact fun h => h (regular S)

/-- Identity bimodule. -/
def diagonal (S : Gray.Algebra (gray P) ⟨a⟩) : Bimodule S S :=
  ⟨a, idem S, idem S⟩

/-- Relative product, in diagrammatic order. -/
def relative (x : Bimodule S T) (y : Bimodule T U) : Bimodule S U :=
  ⟨y.val * x.val, by rw [← mul_assoc, y.property.1], by rw [mul_assoc, x.property.2]⟩

theorem relative_assoc (x : Bimodule S T) (y : Bimodule T U) (z : Bimodule U V) :
    relative (relative x y) z = relative x (relative y z) :=
  Subtype.ext (mul_assoc _ _ _).symm

@[simp] theorem relative_left (x : Bimodule S T) : relative (diagonal S) x = x :=
  Subtype.ext x.property.2

@[simp] theorem relative_right (x : Bimodule S T) : relative x (diagonal T) = x :=
  Subtype.ext x.property.1

theorem relative_mono {x x' : Bimodule S T} {y y' : Bimodule T U}
    (p : x ≤ x') (q : y ≤ y') : relative x y ≤ relative x' y' :=
  mul_le_mul' q p

theorem evaluate_id (S : Gray.Algebra (gray P) ⟨a⟩) :
    evaluate (modules S).identity = diagonal S := rfl

/-- Composition of module functors is carried to relative product. -/
theorem evaluate_comp (F : (modules S).Maps (modules T)) (G : (modules T).Maps (modules U)) :
    evaluate (thenMap F G) = relative (evaluate F) (evaluate G) := by
  apply Subtype.ext
  exact congrArg Module.obj ((congrArg G.val (cyclic T (F.val (regular S)))).symm.trans
    (G.property (regular T) _))

/-- Invertibility for bimodules is equivalent to external module equivalence. -/
theorem morita_iff (S : Gray.Algebra (gray P) ⟨a⟩) (T : Gray.Algebra (gray P) ⟨b⟩) :
    (∃ F : (modules S).Maps (modules T), ∃ G : (modules T).Maps (modules S),
      thenMap F G = (modules S).identity ∧ thenMap G F = (modules T).identity) ↔
    (∃ x : Bimodule S T, ∃ y : Bimodule T S,
      relative x y = diagonal S ∧ relative y x = diagonal T) := by
  constructor
  · rintro ⟨F, G, h, k⟩
    exact ⟨evaluate F, evaluate G, by rw [← evaluate_comp, h, evaluate_id],
      by rw [← evaluate_comp, k, evaluate_id]⟩
  · rintro ⟨x, y, h, k⟩
    refine ⟨tensorWith x, tensorWith y, (eilenbergWatts S S).injective ?_,
      (eilenbergWatts T T).injective ?_⟩
    · change evaluate _ = evaluate _
      rw [evaluate_comp, evaluate_tensorWith, evaluate_tensorWith, h, evaluate_id]
    · change evaluate _ = evaluate _
      rw [evaluate_comp, evaluate_tensorWith, evaluate_tensorWith, k, evaluate_id]

end CatLib.TwoCategory.Gray.Ordered
