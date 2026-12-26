/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Grothendieck.Dual
public import CatLib.TensorCategory.Grothendieck.Multiplicity

@[expose] public section
open CatLib
section

/-! # The classes of the simple objects form a basis of the Grothendieck ring -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsMultitensor k C]

include k

/-- The classes of the chosen representatives form a basis even in the
non-semisimple case. -/
theorem exists_basis_simpleClass :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C), ∀ a, b a = of a.rep := by
  let := AdmitsMultitensor.rigidCategory k C
  let := AdmitsLocallyFinite.toAbelian k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  let := AdmitsMultitensor.withDuals k C
  exact ⟨compositionBasis k, compositionBasis_apply k⟩

/-- The simple classes are linearly independent for a multitensor category. -/
theorem linearIndependent_mk_out :
    LinearIndependent ℤ fun a : SimpleClass C => (of a.rep : GrothendieckRing C) := by
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  simpa only [← hb] using b.linearIndependent

end CatLib.GrothendieckRing

end

section

/-! # Frobenius–Perron dimensions in a fusion category -/

namespace CatLib.GrothendieckRing

open CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module ZPlusRingB

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

include k

/-- In a fusion category, the Grothendieck ring has a basis indexed by the isomorphism classes
of simple objects, formed by the classes of their representatives, which is a transitive
`ℤ₊`-basis. -/
theorem exists_basis_isTransitiveZPlusRing :
    ∃ b : Basis (SimpleClass C) ℤ (GrothendieckRing C),
      (∀ a, b a = of a.rep) ∧ Set.range b = simpleClasses C ∧ IsZPlusBasis b ∧
        IsTransitiveZPlusRing b := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨b, hb⟩ := exists_basis_simpleClass k (C := C)
  have hr : Set.range b = simpleClasses C := by
    rw [simpleClasses_eq_range (C := C)]
    exact congrArg Set.range (funext hb)
  exact ⟨b, hb, hr, isZPlusBasis_of_isFusion k b hr, isTransitiveZPlusRing_of_isFusion k b hr⟩

/-- **Multiplicativity.** In a fusion category, `FPdim (X ⊗ Y) = FPdim X * FPdim Y`. -/
theorem perronEigenvalue_mk_tensor_of_isFusion (X Y : C) :
    perronEigenvalue (of (X ⊗ Y) : GrothendieckRing C) =
      perronEigenvalue (of X : GrothendieckRing C) * perronEigenvalue (of Y) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_tensor k b hb X Y

/-- In a fusion category, `FPdim 𝟙 = 1`. -/
theorem perronEigenvalue_mk_unit_of_isFusion :
    perronEigenvalue (of (𝟙_ C) : GrothendieckRing C) = 1 := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_unit k b hb

/-- **Additivity.** In a fusion category, `FPdim Y = FPdim X + FPdim Z` for every short exact
sequence `0 ⟶ X ⟶ Y ⟶ Z ⟶ 0`. -/
theorem perronEigenvalue_mk_shortExact_of_isFusion {T : ShortComplex C} (hT : T.ShortExact) :
    perronEigenvalue (of T.X₂ : GrothendieckRing C) =
      perronEigenvalue (of T.X₁ : GrothendieckRing C) + perronEigenvalue (of T.X₃) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_shortExact k b hb hT

/-- In a fusion category, `FPdim X ≥ 1` for every non-zero object `X`. -/
theorem one_le_perronEigenvalue_mk_of_isFusion (X : C) (hX : ¬ IsZero X) :
    1 ≤ perronEigenvalue (of X : GrothendieckRing C) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact one_le_perronEigenvalue_mk k b hb X hX

/-- **Duals.** In a fusion category, if `Y` is a dual of `X` then `FPdim Y = FPdim X`. -/
theorem perronEigenvalue_mk_eq_of_exactPairing_of_isFusion (X Y : C) [ExactPairing X Y] :
    perronEigenvalue (of Y : GrothendieckRing C) = perronEigenvalue (of X) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact perronEigenvalue_mk_eq_of_exactPairing k b hb X Y

/-- **The Frobenius–Perron dimension is a character.** In a fusion category there is a ring
homomorphism from the Grothendieck ring to the reals whose value on the class of each object
`X` is `FPdim X`. -/
theorem exists_ringHom_eq_perronEigenvalue_mk_of_isFusion :
    ∃ χ : GrothendieckRing C →+* ℝ,
      ∀ X : C, χ (of X) = perronEigenvalue (of X : GrothendieckRing C) := by
  obtain ⟨b, -, hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  exact exists_ringHom_eq_perronEigenvalue_mk k b hb

/-- **Uniqueness of the dimension character.** In a fusion category, a ring homomorphism from
the Grothendieck ring to the reals that is non-negative on the classes of the simple objects
sends the class of every object `X` to `FPdim X`. -/
theorem perronEigenvalue_mk_eq_of_ringHom_nonneg (χ : GrothendieckRing C →+* ℝ)
    (hχ : ∀ X : C, Simple X → 0 ≤ χ (of X)) (X : C) :
    perronEigenvalue (of X : GrothendieckRing C) = χ (of X) := by
  obtain ⟨b, hb', hb, hZ, hT⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have := finite_of_isFusion k b hb
  rw [perronEigenvalue_mk_eq_FPdim k b hb]
  exact FPdim_eq_of_ringHom_nonneg b hZ hT χ (fun a => by rw [hb']; exact hχ _ inferInstance) _

/-- In a fusion category, the sum of the squares of the Frobenius–Perron dimensions of the
simple objects, one for each isomorphism class, is at least the number of these classes. -/
theorem natCard_simpleClass_le_finsum_sq :
    (Nat.card (SimpleClass C) : ℝ) ≤
      ∑ᶠ a : SimpleClass C, perronEigenvalue (of a.rep : GrothendieckRing C) ^ 2 := by
  have := SimpleClass.finite_of_admits k C
  cases nonempty_fintype (SimpleClass C)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := one_le_perronEigenvalue_mk_of_isFusion k a.rep (Simple.not_isZero _)
  rw [Nat.cast_one]
  nlinarith

/-! ### Objects of dimension one -/

section Invertible

/-- In a fusion category an object whose class has largest eigenvalue `0` is a zero object. -/
theorem isZero_of_perronEigenvalue_mk_eq_zero {W : C}
    (hW : perronEigenvalue (of W : GrothendieckRing C) = 0) : IsZero W := by
  by_contra hW0
  have := one_le_perronEigenvalue_mk_of_isFusion k W hW0
  linarith

/-- In a fusion category, an object with a tensor inverse has largest eigenvalue `1`: if
`X ⊗ Y` is isomorphic to the unit object, the largest eigenvalue of the class of `X` is `1`. -/
theorem perronEigenvalue_mk_eq_one_of_tensor_iso_unit {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    perronEigenvalue (of X : GrothendieckRing C) = 1 := by
  have h1 : perronEigenvalue (of X : GrothendieckRing C) * perronEigenvalue (of Y) = 1 := by
    rw [← perronEigenvalue_mk_tensor_of_isFusion k, perronEigenvalue_mk_eq_of_iso e,
      perronEigenvalue_mk_unit_of_isFusion k]
  have hX0 : ¬ IsZero X := fun h => by
    rw [perronEigenvalue_mk_of_isZero h, zero_mul] at h1
    exact zero_ne_one h1
  have hY0 : ¬ IsZero Y := fun h => by
    rw [perronEigenvalue_mk_of_isZero h, mul_zero] at h1
    exact zero_ne_one h1
  have hX := one_le_perronEigenvalue_mk_of_isFusion k X hX0
  have hY := one_le_perronEigenvalue_mk_of_isFusion k Y hY0
  nlinarith

/-- **Objects of dimension one are invertible.** In a fusion category, if the largest
eigenvalue of the class of `X` is `1` and `Y` is a dual of `X`, then the coevaluation
`𝟙 ⟶ X ⊗ Y` and the evaluation `Y ⊗ X ⟶ 𝟙` are isomorphisms. -/
theorem isIso_coevaluation_evaluation_of_perronEigenvalue_mk_eq_one (X Y : C) [ExactPairing X Y]
    (h : perronEigenvalue (of X : GrothendieckRing C) = 1) :
    IsIso (η_ X Y) ∧ IsIso (ε_ X Y) := by
  have hX0 : ¬ IsZero X := fun h0 => by
    rw [perronEigenvalue_mk_of_isZero h0] at h
    exact zero_ne_one h
  have hunit := AdmitsTensor.simple_unit k C
  have hmp := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have hY : perronEigenvalue (of Y : GrothendieckRing C) = 1 := by
    rw [perronEigenvalue_mk_eq_of_exactPairing_of_isFusion k X Y, h]
  obtain ⟨χ, hχ⟩ := exists_ringHom_eq_perronEigenvalue_mk_of_isFusion k (C := C)
  have hzero : ∀ W : C, perronEigenvalue (of W : GrothendieckRing C) = 0 → IsZero W :=
    fun W hW => isZero_of_perronEigenvalue_mk_eq_zero k hW
  obtain ⟨a, ha⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hid : 𝟙 X ≠ 0 := fun h0 => hX0 ((IsZero.iff_id_eq_zero X).mpr h0)
  constructor
  · have hne : η_ X Y ≠ 0 := (exactPairing_maps_ne_zero X Y hid).1
    have hmono : Mono (η_ X Y) := mono_of_nonzero_from_simple hne
    have hW : (of (X ⊗ Y) : GrothendieckRing C) = 1 + of (cokernel (η_ X Y)) := by
      rw [mk_eq_add_of_mono_of_isColimit (η_ X Y) (cokernel.π _) (cokernel.condition _)
        (cokernelIsCokernel _), of_unit]
    have h2 := congrArg χ hW
    rw [map_add, map_one, hχ, hχ, perronEigenvalue_mk_tensor_of_isFusion k, h, hY] at h2
    have hW0 : IsZero (cokernel (η_ X Y)) := hzero _ (by linarith)
    have hepi : Epi (η_ X Y) := Preadditive.epi_of_isZero_cokernel _ hW0
    exact isIso_of_mono_of_epi _
  · have hne : ε_ X Y ≠ 0 := (exactPairing_maps_ne_zero X Y hid).2
    have hepi : Epi (ε_ X Y) := epi_of_nonzero_to_simple hne
    have hS : (ShortComplex.mk (kernel.ι (ε_ X Y)) (ε_ X Y) (kernel.condition _)).ShortExact :=
      ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _))
        inferInstance hepi
    have hW : (of (Y ⊗ X) : GrothendieckRing C) = of (kernel (ε_ X Y)) + 1 := by
      rw [← of_unit]
      exact of_shortExact _ hS
    have h2 := congrArg χ hW
    rw [map_add, map_one, hχ, hχ, perronEigenvalue_mk_tensor_of_isFusion k, h, hY] at h2
    have hW0 : IsZero (kernel (ε_ X Y)) := hzero _ (by linarith)
    have hmono : Mono (ε_ X Y) := Preadditive.mono_of_isZero_kernel _ hW0
    exact isIso_of_mono_of_epi _

/-- In a fusion category, an object whose class has largest eigenvalue `1` has a dual for which
the evaluation and the coevaluation are isomorphisms. -/
theorem exists_exactPairing_isIso_of_perronEigenvalue_mk_eq_one (X : C)
    (h : perronEigenvalue (of X : GrothendieckRing C) = 1) :
    ∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y) := by
  obtain ⟨r⟩ := AdmitsMultitensor.hasDuals (k := k) (C := C)
  have h1 := isIso_coevaluation_evaluation_of_perronEigenvalue_mk_eq_one k X (Xᘁ) h
  exact ⟨Xᘁ, inferInstance, h1.2, h1.1⟩

/-- In a fusion category, an object `X` with a dual `Y` whose coevaluation `𝟙 ⟶ X ⊗ Y` is an
isomorphism has class of largest eigenvalue `1`. -/
theorem perronEigenvalue_mk_eq_one_of_isIso_coevaluation (X Y : C) [ExactPairing X Y]
    [IsIso (η_ X Y)] : perronEigenvalue (of X : GrothendieckRing C) = 1 :=
  perronEigenvalue_mk_eq_one_of_tensor_iso_unit k (asIso (η_ X Y)).symm

/-- In a fusion category the classes of all simple objects have largest eigenvalue `1` exactly
when the sum of the squares of these eigenvalues over the isomorphism classes of simple objects
is the number of these classes. -/
theorem forall_simple_perronEigenvalue_mk_eq_one_iff :
    (∀ X : C, Simple X → perronEigenvalue (of X : GrothendieckRing C) = 1) ↔
      ∑ᶠ a : SimpleClass C, perronEigenvalue (of a.rep : GrothendieckRing C) ^ 2 =
        Nat.card (SimpleClass C) := by
  have hfin := SimpleClass.finite_of_admits k C
  cases nonempty_fintype (SimpleClass C)
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones,
    Nat.cast_sum]
  have hge : ∀ a : SimpleClass C,
      (1 : ℝ) ≤ perronEigenvalue (of a.rep : GrothendieckRing C) ^ 2 := fun a =>
    one_le_pow₀ (one_le_perronEigenvalue_mk_of_isFusion k a.rep (Simple.not_isZero _))
  constructor
  · intro h
    exact Finset.sum_congr rfl fun a _ => by rw [h a.rep inferInstance, one_pow, Nat.cast_one]
  · intro h X hX
    have hle : ∀ a ∈ (Finset.univ : Finset (SimpleClass C)),
        ((1 : ℕ) : ℝ) ≤ perronEigenvalue (of a.rep : GrothendieckRing C) ^ 2 := fun a _ => by
      rw [Nat.cast_one]
      exact hge a
    have heq := (Finset.sum_eq_sum_iff_of_le hle).1 h.symm (SimpleClass.of X) (Finset.mem_univ _)
    obtain ⟨e⟩ := SimpleClass.rep_iso X
    rw [← perronEigenvalue_mk_eq_of_iso e]
    have h1 := one_le_perronEigenvalue_mk_of_isFusion k (SimpleClass.of X).rep
      (Simple.not_isZero _)
    rw [Nat.cast_one] at heq
    nlinarith

end Invertible

end CatLib.GrothendieckRing

end
