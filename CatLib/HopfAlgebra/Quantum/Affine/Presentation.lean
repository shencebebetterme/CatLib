/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.Affine.Basic
public import CatLib.HopfAlgebra.Quantum.Presentation
public import CatLib.HopfAlgebra.Quantum.TorusMonomial

@[expose] public section
namespace CatLib

/-
The defining relations of the quantum affine algebra and the subalgebra on the finite nodes.
-/

/-!
# The quantum affine algebra: relations and universal property

* the images in `QuantumGroup.QuantumAffine C q` of the defining relations;
* `QuantumAffine.lift`: the universal property;
* the relations of the finite quantum group for the `x^±_{i,0}` and `k_i^{±1}`, which give the map
  from the finite quantum group.
-/

namespace QuantumGroup

namespace QuantumAffine

open FreeAlgebra

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- Related words have the same image. -/
theorem mk_eq_of_rel {u v : FreeAlgebra ℂ (Gen I)} (h : Rel C q u v) : mk C q u = mk C q v :=
  RingQuot.mkAlgHom_rel ℂ h

/-- The quotient map is surjective. -/
theorem mk_surjective : Function.Surjective (mk C q) :=
  RingQuot.mkAlgHom_surjective ℂ _

section lift

variable {B : Type*} [Semiring B] [Algebra ℂ B]

/-- The universal property: values on the generators that respect the relations give an algebra
map out of the quantum affine algebra. -/
noncomputable def lift (g : Gen I → B)
    (hg : ∀ u v, Rel C q u v → FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g v) :
    QuantumAffine C q →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ g, hg⟩

/-- The lift on the image of a word is the lift of the word. -/
@[simp]
theorem lift_mk (g : Gen I → B)
    (hg : ∀ u v, Rel C q u v → FreeAlgebra.lift ℂ g u = FreeAlgebra.lift ℂ g v)
    (u : FreeAlgebra ℂ (Gen I)) : lift g hg (mk C q u) = FreeAlgebra.lift ℂ g u :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- An algebra map out of the quantum affine algebra is determined by the generators. -/
theorem algHom_ext {f g : QuantumAffine C q →ₐ[ℂ] B}
    (h : ∀ a : Gen I, f (mk C q (ι ℂ a)) = g (mk C q (ι ℂ a))) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext a
  exact h a

end lift

section relations

/-- `k_i^s k_i^{-s} = 1`. -/
theorem k_mul_k_neg (s : ℤˣ) (i : I) : k C q s i * k C q (-s) i = 1 := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK s i * freeK (-s) i) (v := 1)
    (.inr <| .inr <| .inl ⟨s, i, rfl, rfl⟩)
  rwa [map_mul, map_one] at this

/-- The `k_i` commute. -/
theorem k_mul_k_comm (i j : I) : k C q 1 i * k C q 1 j = k C q 1 j * k C q 1 i := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeK 1 j)
    (v := freeK 1 j * freeK 1 i) (.inr <| .inr <| .inr <| .inl ⟨i, j, rfl, rfl⟩)
  rwa [map_mul, map_mul] at this

/-- `k_i x^s_{j,r} = q_i^{s a_ij} x^s_{j,r} k_i`. -/
theorem k_mul_x (s : ℤˣ) (i j : I) (r : ℤ) :
    k C q 1 i * x C q s j r =
      ((qPow C q i ^ ((s : ℤ) * C.A i j) : ℂˣ) : ℂ) • (x C q s j r * k C q 1 i) := by
  have := mk_eq_of_rel (C := C) (q := q) (u := freeK 1 i * freeX s j r)
    (v := ((qPow C q i ^ ((s : ℤ) * C.A i j) : ℂˣ) : ℂ) • (freeX s j r * freeK 1 i))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨s, i, j, r, rfl, rfl⟩)
  rwa [map_smul, map_mul, map_mul] at this

/-- `x^+_{i,r}` and `x^-_{j,l}` commute for `i ≠ j`. -/
theorem x_mul_x_of_ne {i j : I} (hij : i ≠ j) (r l : ℤ) :
    x C q 1 i r * x C q (-1) j l = x C q (-1) j l * x C q 1 i r := by
  have := mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i r * freeX (-1) j l - freeX (-1) j l * freeX 1 i r) (v := 0)
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, j, r, l, hij, rfl, rfl⟩)
  rw [map_sub, map_mul, map_mul, map_zero, sub_eq_zero] at this
  exact this

/-- The exponential series starts with `1`. -/
theorem expCoeff_zero {A : Type*} [Ring A] [Algebra ℂ A] (a : ℕ → A) : expCoeff a 0 = 1 := by
  simp [expCoeff]

/-- `φ^s_{i,0} = k_i^s`. -/
theorem phi_zero (s : ℤˣ) (i : I) : phi C q s i 0 = k C q s i := by
  simp [phi, k, freePhi, expCoeff_zero]

/-- The commutator of `x^+_{i,0}` and `x^-_{i,0}`. -/
theorem x_zero_commutator (i : I) :
    x C q 1 i 0 * x C q (-1) i 0 - x C q (-1) i 0 * x C q 1 i 0 =
      ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ • (k C q 1 i - k C q (-1) i) := by
  have := mk_eq_of_rel (C := C) (q := q)
    (u := freeX 1 i 0 * freeX (-1) i 0 - freeX (-1) i 0 * freeX 1 i 0)
    (v := ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))⁻¹ •
      (freeCPow (0 - 0) * freePhi C q 1 i (0 + 0) -
        freeCPow (0 - 0) * freePhi C q (-1) i (0 + 0)))
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨i, 0, 0, rfl, rfl⟩)
  simpa [x, k, freePhi, expCoeff_zero, freeCPow] using this

end relations

section kMonomial

variable (C q) in
/-- The generator `k_i` as a unit. -/
noncomputable def kUnit (i : I) : (QuantumAffine C q)ˣ where
  val := k C q 1 i
  inv := k C q (-1) i
  val_inv := k_mul_k_neg 1 i
  inv_val := by simpa using k_mul_k_neg (C := C) (q := q) (-1) i

theorem kUnit_comm (i j : I) : Commute (kUnit C q i) (kUnit C q j) :=
  Units.ext (k_mul_k_comm i j)

variable (C q) in
/-- The monomial `∏ k_i ^ μ_i`. -/
noncomputable def kMonomial := torusMonomial (kUnit C q) kUnit_comm

@[simp] theorem kMonomial_zero : kMonomial C q (0 : I →₀ ℤ) = 1 :=
  torusMonomial_zero _ _

theorem kMonomial_add (μ ν : I →₀ ℤ) :
    kMonomial C q (μ + ν) = kMonomial C q μ * kMonomial C q ν :=
  torusMonomial_add _ _ _ _

@[simp] theorem kMonomial_single (i : I) (n : ℤ) :
    kMonomial C q (Finsupp.single i n) = kUnit C q i ^ n :=
  torusMonomial_single _ _ _ _

/-- `k^μ x^s_{j,r} = q^{s (μ, α_j)} x^s_{j,r} k^μ`. -/
theorem kMonomial_mul_x (μ : I →₀ ℤ) (s : ℤˣ) (j : I) (r : ℤ) :
    (kMonomial C q μ : QuantumAffine C q) * x C q s j r =
      ((q ^ ((s : ℤ) * C.rootPairing j μ) : ℂˣ) : ℂ) •
        (x C q s j r * (kMonomial C q μ : QuantumAffine C q)) :=
  torusMonomial_mul (kUnit C q) kUnit_comm C q j s (x C q s j r)
    (fun i => k_mul_x s i j r) μ

end kMonomial

end QuantumAffine

end QuantumGroup
