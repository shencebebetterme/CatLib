/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:27:10 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.PresentationQuotient

/-!
# Ordered products span the presented algebra (EGNO 7.14.5 and 7.14.8)

The generators can be put in order by the cross relations. If one model
has unique ordered expressions, the universal map to that model is an
isomorphism, and the ideal of relations is exactly its kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.OrderedPresentation

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u v

variable {k A B : Type u} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
variable {E : Type v} [Semiring E] [Algebra k E]
variable (r : B → A → A ⊗[k] B)
variable (f : A →ₐ[k] E) (g : B →ₐ[k] E)
    (h : ∀ b a, g b * f a = ordered f g (r b a))

/-- Left multiplication from the first factor and right multiplication
from the second factor preserve the order. -/
theorem ordered_map_mul (a : A) (b : B) (t : A ⊗[k] B) :
    ordered f g (TensorProduct.map (LinearMap.mulLeft k a) (LinearMap.mulRight k b) t) =
      f a * ordered f g t * g b := by
  induction t with
  | tmul x y => simp [mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

include h in
/-- The product rule for two ordered pure tensors, abstracting (7.47). -/
theorem ordered_mul_ordered (a : A) (b : B) (a' : A) (b' : B) :
    ordered f g (a ⊗ₜ[k] b) * ordered f g (a' ⊗ₜ[k] b') =
      ordered f g (TensorProduct.map (LinearMap.mulLeft k a) (LinearMap.mulRight k b')
        (r b a')) := by
  rw [ordered_map_mul, ← h, ordered_tmul, ordered_tmul]
  simp only [mul_assoc]

include h in
/-- Every product of two ordered linear combinations is ordered again. -/
theorem range_mul {x y : E} (hx : x ∈ LinearMap.range (ordered f g))
    (hy : y ∈ LinearMap.range (ordered f g)) : x * y ∈ LinearMap.range (ordered f g) := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  induction s with
  | add a b ha hb =>
    rw [map_add, add_mul]
    exact Submodule.add_mem _ ha hb
  | tmul a b =>
    induction t with
    | add x y hx hy =>
      rw [map_add, mul_add]
      exact Submodule.add_mem _ hx hy
    | tmul x y => exact ⟨_, (ordered_mul_ordered r f g h a b x y).symm⟩

/-- For arbitrary cross relations the quotient is spanned by ordered
products. No injectivity of the two structure maps is required. -/
theorem ordered_surjective : Function.Surjective (ordered (left r) (right r)) := by
  intro z
  obtain ⟨w, rfl⟩ := proj_surjective r z
  change proj r w ∈ LinearMap.range (ordered (left r) (right r))
  induction w using free_induction with
  | left a => exact ⟨a ⊗ₜ[k] (1 : B), by rw [ordered_tmul, map_one, mul_one, proj_inl]⟩
  | right b => exact ⟨(1 : A) ⊗ₜ[k] b, by rw [ordered_tmul, map_one, one_mul, proj_inr]⟩
  | add u v hu hv =>
    rw [map_add]
    exact Submodule.add_mem _ hu hv
  | mul u v hu hv =>
    rw [map_mul]
    exact range_mul r _ _ (cross r) hu hv

variable (bij : Function.Bijective (ordered f g))

include bij in
/-- Uniqueness and existence of ordered expressions in a target imply
bijectivity of the map out of the quotient. -/
theorem lift_bijective : Function.Bijective (lift r f g h) := by
  constructor
  · intro x y e
    obtain ⟨s, rfl⟩ := ordered_surjective r x
    obtain ⟨t, rfl⟩ := ordered_surjective r y
    rw [lift_ordered, lift_ordered] at e
    exact congrArg _ (bij.1 e)
  · intro x
    obtain ⟨t, rfl⟩ := bij.2 x
    exact ⟨_, lift_ordered r f g h t⟩

/-- A model with a bijective ordered multiplication realizes the free-product
presentation as an algebra isomorphism. -/
def equiv : Quotient r ≃ₐ[k] E := AlgEquiv.ofBijective _ (lift_bijective r f g h bij)

@[simp] theorem equiv_proj (x : free k A B) :
    equiv r f g h bij (proj r x) = freeLift f g x := rfl

@[simp] theorem equiv_left (a : A) : equiv r f g h bij (left r a) = f a :=
  lift_left r f g h a

@[simp] theorem equiv_right (b : B) : equiv r f g h bij (right r b) = g b :=
  lift_right r f g h b

@[simp] theorem equiv_ordered (t : A ⊗[k] B) :
    equiv r f g h bij (ordered (left r) (right r) t) = ordered f g t :=
  lift_ordered r f g h t

include h bij in
/-- In the presence of a model with unique normal forms, the cross
relations generate the entire kernel in the free product. -/
theorem ker_freeLift_eq_ideal : TwoSidedIdeal.ker (freeLift f g).toRingHom = ideal r := by
  refine le_antisymm ?_ (ideal_le_ker r f g h)
  intro x hx
  rw [← ker_proj]
  apply (TwoSidedIdeal.mem_ker _).mpr
  apply (equiv r f g h bij).injective
  change equiv r f g h bij (proj r x) = equiv r f g h bij 0
  rw [map_zero, equiv_proj]
  exact (TwoSidedIdeal.mem_ker _).mp hx

end CatLib.OrderedPresentation
