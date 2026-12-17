/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:39:23 +08:00
-/
module

public import Mathlib.Order.Filter.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.BigOperators.Pi

/-! # Germs of dependent sections along a filter

The fibers of a family of morphism spaces can vary with the index.
We therefore use a dependent version of a germ. All operations descend
pointwise and equality is precisely eventual equality.
-/

@[expose] public section
noncomputable section
namespace CatLib.ReducedProduct
open Filter
set_option backward.isDefEq.respectTransparency false
universe w u v v' v''

/-- Two sections agree in the reduced product when they agree on a
set belonging to the filter. -/
def eventual {ι : Type*} (U : Filter ι) (X : ι → Type*) : Setoid (∀ i, X i) where
  r f g := ∀ᶠ i in U, f i = g i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl,
    fun h => h.mono fun _ e => e.symm,
    fun h g => (h.and g).mono fun _ e => e.1.trans e.2⟩

/-- Germs of sections of a family of types. -/
def DepGerm {ι : Type*} (U : Filter ι) (X : ι → Type*) := Quotient (eventual U X)

namespace DepGerm

variable {ι : Type w} {U : Filter ι} {X : ι → Type v} {Y : ι → Type v'} {Z : ι → Type v''}

/-- The germ represented by a section. -/
def mk (U : Filter ι) (x : ∀ i, X i) : DepGerm U X := Quotient.mk _ x

theorem mk_eq {x y : ∀ i, X i} : mk U x = mk U y ↔ ∀ᶠ i in U, x i = y i :=
  ⟨Quotient.exact,@Quotient.sound _ (eventual U X) x y⟩

theorem surjective (U : Filter ι) (X : ι → Type*) : Function.Surjective (mk U (X := X)) :=
  Quotient.mk_surjective

@[elab_as_elim] theorem induction {motive : DepGerm U X → Prop} (f : DepGerm U X)
    (h : ∀ x, motive (mk U x)) : motive f := Quotient.inductionOn f h

/-- Descent of pointwise unary maps. -/
def map (f : ∀ i, X i → Y i) : DepGerm U X → DepGerm U Y :=
  Quotient.map (fun x i => f i (x i)) fun _ _ h =>
    Eventually.mono h fun i e => congrArg (f i) e

/-- Descent of pointwise binary maps. -/
def map₂ (f : ∀ i, X i → Y i → Z i) : DepGerm U X → DepGerm U Y → DepGerm U Z :=
  Quotient.map₂ (fun x y i => f i (x i) (y i)) fun _ _ h _ _ g =>
    Eventually.mono (Eventually.and h g) fun i e => congrArg₂ (f i) e.1 e.2

instance [∀ i, Zero (X i)] : Zero (DepGerm U X) := ⟨mk U 0⟩
instance [∀ i, Add (X i)] : Add (DepGerm U X) := ⟨map₂ fun _ => (· + ·)⟩
instance [∀ i, Neg (X i)] : Neg (DepGerm U X) := ⟨map fun _ => Neg.neg⟩
instance [∀ i, Sub (X i)] : Sub (DepGerm U X) := ⟨map₂ fun _ => (· - ·)⟩
instance {R : Type*} [∀ i, SMul R (X i)] : SMul R (DepGerm U X) :=
  ⟨fun r => map fun _ => (r • ·)⟩

variable [∀ i, AddCommGroup (X i)]

instance : AddCommGroup (DepGerm U X) :=
  (surjective U X).addCommGroup (mk U) rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- The projection onto germs is additive. -/
def proj (U : Filter ι) (X : ι → Type*) [∀ i, AddCommGroup (X i)] :
    (∀ i, X i) →+ DepGerm U X where
  toFun := mk U
  map_zero' := rfl
  map_add' _ _ := rfl

instance {R : Type*} [Semiring R] [∀ i, Module R (X i)] : Module R (DepGerm U X) :=
  Function.Surjective.module R (proj U X) (surjective U X) (fun _ _ => rfl)

theorem sum_mk {J : Type*} (s : Finset J) (f : J → ∀ i, X i) :
    ∑ j ∈ s, mk U (f j) = mk U (fun i => ∑ j ∈ s, f j i) := by
  have h := (map_sum (proj U X) f s).symm
  have e : ∑ j ∈ s, f j = fun i => ∑ j ∈ s, f j i := by
    funext i
    rw [Finset.sum_apply]
  rw [e] at h
  exact h

end DepGerm
end CatLib.ReducedProduct
