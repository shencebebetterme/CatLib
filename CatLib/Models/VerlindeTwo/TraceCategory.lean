/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:08:01 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.TensorWords
public import CatLib.CategoryTheory.Abelian.TraceQuotient
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # The trace category of tensor-generated quantum modules

Objects are summands of finite sums of tensor words in the alcove
modules. Morphisms intertwine the generators, every divided power
and the integer weights. We take the actual categorical quotient of
these hom spaces by the quantum trace radical.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CategoryTheory Matrix QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8)

/-- A based module in the additive idempotent completion of tensor words. -/
structure Summand where
  I : Type
  [finite : Fintype I]
  [decideEq : DecidableEq I]
  act : DividedOperators k I
  presentation : Envelope hq act

attribute [instance] Summand.finite Summand.decideEq

namespace Summand
variable {hq}

def hom (X Y : Summand hq) : Submodule k (Matrix Y.I X.I k) where
  carrier := {f | DividedIntertwines Y.act X.act f}
  zero_mem' := ⟨fun _ => by simp,fun _ _ => by simp,fun _ _ h => (h rfl).elim⟩
  add_mem' {f g} (u : DividedIntertwines _ _ f) (v : DividedIntertwines _ _ g) := by
    refine ⟨fun a => ?_,fun a n => ?_,?_⟩
    · rw [Matrix.mul_add, Matrix.add_mul, u.basic a, v.basic a]
    · rw [Matrix.mul_add, Matrix.add_mul, u.powers a n, v.powers a n]
    intro i j h
    by_contra w
    exact h (by rw [Matrix.add_apply, not_not.mp (mt (u.weights i j) w),
      not_not.mp (mt (v.weights i j) w),add_zero])
  smul_mem' r f (u : DividedIntertwines _ _ f) := by
    refine ⟨fun a => ?_,fun a n => ?_,?_⟩
    · rw [Matrix.mul_smul,Matrix.smul_mul,u.basic a]
    · rw [Matrix.mul_smul,Matrix.smul_mul,u.powers a n]
    exact fun i j h => u.weights i j fun e => h (by simp [e])

instance : Category (Summand hq) where
  Hom X Y := ↥(hom X Y)
  id X := ⟨1,DividedIntertwines.id X.act⟩
  comp f g := ⟨g.val * f.val, DividedIntertwines.comp g.property f.property⟩
  id_comp f := Subtype.ext (Matrix.mul_one f.val)
  comp_id f := Subtype.ext (Matrix.one_mul f.val)
  assoc f g h := Subtype.ext (Matrix.mul_assoc h.val g.val f.val).symm

instance : Preadditive (Summand hq) where
  homGroup X Y := inferInstanceAs (AddCommGroup ↥(hom X Y))
  add_comp _ _ _ f g h := Subtype.ext (Matrix.mul_add h.val f.val g.val)
  comp_add _ _ _ f g h := Subtype.ext (Matrix.add_mul g.val h.val f.val)

instance : Linear k (Summand hq) where
  homModule X Y := inferInstanceAs (Module k ↥(hom X Y))
  smul_comp _ _ _ r f g := Subtype.ext (Matrix.mul_smul g.val r f.val)
  comp_smul _ _ _ f r g := Subtype.ext (Matrix.smul_mul r g.val f.val)

variable (hq)

def ofWord {I : Type} [Fintype I] [DecidableEq I] {A : DividedOperators k I} (w : Word hq A) :
    Summand hq where
  I := I
  act := A
  presentation := {
    S := Unit
    J := fun _ => I
    moduleAt := fun _ => A
    word := fun _ => w
    i := fun _ => 1
    p := fun _ => 1
    incl := fun _ => .id _
    proj := fun _ => .id _
    total := by simp }

def alcove (a : Weight) : Summand hq := ofWord hq (.single a)

/-- The trace on the actual module category, before projection. -/
def qtrace : CyclicTrace k (Summand hq) k where
  tr X := (Matrix.traceLinearMap X.I k k) ∘ₗ
    (LinearMap.mul k _ (X.act.ops K) ∘ₗ (hom X X).subtype)
  cyclic {X Y} f g := Resolution.cycle (A := X.act) (B := Y.act) f.property g.val

abbrev Quotient := (qtrace hq).Quot
abbrev project := (qtrace hq).project

end Summand
end CatLib.VerlindeTwo
