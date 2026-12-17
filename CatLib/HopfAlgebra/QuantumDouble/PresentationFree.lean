/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:22:59 +08:00
-/
module

public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# A binary free product of algebras

Specialize Mathlib's indexed free product to two algebras. Its universal
property also gives induction on expressions in the two families of generators.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrderedPresentation

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v

/-- Index two algebra factors without imposing an order on their products. -/
def factor (A B : Type u) : Bool → Type u
  | false => A
  | true => B

instance (A B : Type u) [Ring A] [Ring B] (i : Bool) : Ring (factor A B i) := by
  cases i
  · exact inferInstanceAs (Ring A)
  · exact inferInstanceAs (Ring B)

instance (k A B : Type u) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
    (i : Bool) : Algebra k (factor A B i) := by
  cases i
  · exact inferInstanceAs (Algebra k A)
  · exact inferInstanceAs (Algebra k B)

section
variable (k A B : Type u) [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The free product of the two algebras over `k`. -/
abbrev free := LinearAlgebra.FreeProduct k (factor A B)

/-- The first factor of the free product. -/
def inl : A →ₐ[k] free k A B := LinearAlgebra.FreeProduct.ι k (factor A B) false

/-- The second factor of the free product. -/
def inr : B →ₐ[k] free k A B := LinearAlgebra.FreeProduct.ι k (factor A B) true

end

variable {k A B : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {E : Type v} [Semiring E] [Algebra k E]

/-- A pair of algebra maps extends along the two inclusions, with no
commutation condition. -/
def freeLift (f : A →ₐ[k] E) (g : B →ₐ[k] E) : free k A B →ₐ[k] E :=
  LinearAlgebra.FreeProduct.lift k (factor A B) (fun {i} => by
    cases i
    · exact f
    · exact g)

@[simp] theorem freeLift_inl (f : A →ₐ[k] E) (g : B →ₐ[k] E) (a : A) :
    freeLift f g (inl k A B a) = f a := by
  unfold freeLift inl
  rw [← AlgHom.comp_apply, LinearAlgebra.FreeProduct.lift_comp_ι]

@[simp] theorem freeLift_inr (f : A →ₐ[k] E) (g : B →ₐ[k] E) (b : B) :
    freeLift f g (inr k A B b) = g b := by
  unfold freeLift inr
  rw [← AlgHom.comp_apply, LinearAlgebra.FreeProduct.lift_comp_ι]

/-- Maps out of a binary free product agree if they agree on the factors. -/
theorem free_ext {f g : free k A B →ₐ[k] E}
    (ha : ∀ a, f (inl k A B a) = g (inl k A B a))
    (hb : ∀ b, f (inr k A B b) = g (inr k A B b)) : f = g := by
  apply (LinearAlgebra.FreeProduct.lift k (factor A B) (B := E)).symm.injective
  funext i
  cases i
  · exact AlgHom.ext ha
  · exact AlgHom.ext hb

/-- Induction on expressions in the two families. The hypotheses on the
factors already cover all scalars, including zero and one. -/
@[elab_as_elim] theorem free_induction {p : free k A B → Prop} (x : free k A B)
    (left : ∀ a, p (inl k A B a)) (right : ∀ b, p (inr k A B b))
    (add : ∀ u v, p u → p v → p (u + v)) (mul : ∀ u v, p u → p v → p (u * v)) : p x := by
  let S : Subalgebra k (free k A B) := {
    carrier := {y | p y}
    zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using left 0
    one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using left 1
    add_mem' := fun {u v} => add u v
    mul_mem' := fun {u v} => mul u v
    algebraMap_mem' := fun c => by simpa only [Set.mem_ofPred_eq, AlgHom.commutes] using left (algebraMap k A c) }
  let l := (inl k A B).codRestrict S left
  let r := (inr k A B).codRestrict S right
  have h : S.val.comp (freeLift l r) = AlgHom.id k (free k A B) := by
    apply free_ext
    · intro a
      rw [AlgHom.comp_apply, freeLift_inl]
      rfl
    · intro b
      rw [AlgHom.comp_apply, freeLift_inr]
      rfl
  exact (show (freeLift l r x : free k A B) = x from DFunLike.congr_fun h x) ▸
    (show p (freeLift l r x) from (freeLift l r x).property)

end CatLib.OrderedPresentation
