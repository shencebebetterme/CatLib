/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, GroupTheory/MagnusExpansion, Lemmas/GroupTheory/MagnusExpansion, Lemmas/GroupAlgebra/FreeGroupMagnus.
-/
module

public import CatLib.RingTheory.GradedCompletion
public import Mathlib.GroupTheory.FreeGroup.Basic
public import CatLib.GroupTheory.GroupAlgebra.Augmentation
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.FreeAlgebra

@[expose] public section

/-!
# The Magnus expansion of a free group

The Magnus expansion embeds the free group on a set `X` of generators into the units of the
algebra of formal power series in non-commuting variables indexed by `X`: the generator `x`
goes to `1 + X_x`, hence its inverse to `1 - X_x + X_x ^ 2 - ⋯`. The algebra of such power
series is the graded completion of the free algebra on `X` for the grading by degree.

## Main definitions

* `GradedCompletion.onePlus`: the unit `1 + a` of a graded completion, for `a` of degree one.
* `FreeGroup.magnus R X`: the Magnus expansion of the free group on `X` with coefficients in `R`.
-/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The unit `1 + a` of the graded completion, for an element `a` of degree one. Its inverse is
the alternating geometric series `1 - a + a ^ 2 - a ^ 3 + ⋯`, whose term of degree `d` is
`(-a) ^ d`. -/
noncomputable def onePlus (a : A) (ha : a ∈ 𝒜 1) : (GradedCompletion 𝒜)ˣ where
  val := ⟨1 + monomial 1 a, fun d => by
    rw [map_add, coeff_one, coeff_monomial]
    refine Submodule.add_mem _ ?_ ?_
    · split_ifs with h
      · exact h ▸ SetLike.GradedOne.one_mem
      · exact Submodule.zero_mem _
    · split_ifs with h
      · exact h ▸ ha
      · exact Submodule.zero_mem _⟩
  inv := ⟨PowerSeries.mk fun d => (-a) ^ d, fun d => by
    rw [coeff_mk]
    have h := SetLike.pow_mem_graded d (Submodule.neg_mem _ ha)
    rwa [smul_eq_mul, mul_one] at h⟩
  val_inv := Subtype.ext <| by
    change (1 + monomial 1 a) * (PowerSeries.mk fun d => (-a) ^ d) = (1 : PowerSeries A)
    have hm : monomial 1 a = C a * X := by
      rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add, mul_one]
    ext d
    rw [add_mul, one_mul, map_add, coeff_mk, hm, mul_assoc]
    cases d with
    | zero => simp
    | succ d => rw [coeff_C_mul, coeff_succ_X_mul, coeff_mk, coeff_one, pow_succ']; simp
  inv_val := Subtype.ext <| by
    change (PowerSeries.mk fun d => (-a) ^ d) * (1 + monomial 1 a) = (1 : PowerSeries A)
    have hm : monomial 1 a = X * C a := by
      rw [X_eq, ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]
    ext d
    rw [mul_add, mul_one, map_add, coeff_mk, hm, ← mul_assoc]
    cases d with
    | zero => simp
    | succ d => rw [coeff_mul_C, coeff_succ_mul_X, coeff_mk, coeff_one, pow_succ]; simp

end GradedCompletion

/-- The Magnus expansion of the free group on `X`: the homomorphism into the group of units of
the algebra of formal power series in non-commuting variables `X_x`, `x ∈ X`, that sends each
generator `x` to `1 + X_x`. The inverse of a generator therefore goes to
`1 - X_x + X_x ^ 2 - X_x ^ 3 + ⋯`.

See more: cdm-vassiliev-book p.355
Convention: coefficients lie in any commutative ring `R` and generators are indexed by any type `X`, where the source takes the integers and `x_1, …, x_m`; the power series algebra is the graded completion of `FreeAlgebra R X` for the grading by degree. -/
noncomputable def FreeGroup.magnus (R : Type*) [CommRing R] (X : Type*) :
    FreeGroup X →* (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ :=
  FreeGroup.lift fun x =>
    GradedCompletion.onePlus (FreeAlgebra.gradedPart R X) (FreeAlgebra.ι R x) <| by
      rw [FreeAlgebra.gradedPart, pow_one]
      exact Submodule.subset_span ⟨x, rfl⟩

/-!
# Lemmas on the Magnus expansion of a free group

* Values: the values of `FreeGroup.magnus` on the generators and their inverses, its extension
  `FreeGroup.magnusAlg` to the group algebra, and the behaviour of the extension on the powers
  of the augmentation ideal: the `n`-th power goes to series without terms of degree less than
  `n`, and a product of `n` factors `x - 1` with `x` a generator goes to the word in the
  corresponding variables.
* Truncated evaluation of a graded completion (`GradedCompletion.truncEval`).
* The Taylor formula and Magnus' theorem: an element of the group algebra lies in the `n`-th
  power of the augmentation ideal exactly when its Magnus expansion has no terms of degree less
  than `n` (`FreeGroup.mem_augPow_iff_magnusAlg_mem_degreeGE`).
* Injectivity of the Magnus expansion in characteristic zero (`FreeGroup.magnus_injective`).
* The leading coefficient of a reduced word: the expansion of `x_{a₁} ^ e₁ ⋯ x_{a_k} ^ e_k`,
  consecutive generators distinct, contains the word `X_{a₁} ⋯ X_{a_k}` with the coefficient
  `e₁ ⋯ e_k` (`FreeGroup.wordCoeff_magnus_prod_zpow`).
-/

section

/-! ## Values of the Magnus expansion -/

open PowerSeries

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [SetLike.GradedMonoid 𝒜]

/-- The power series underlying the unit `1 + a`. -/
theorem coe_onePlus (a : A) (ha : a ∈ 𝒜 1) :
    ((onePlus 𝒜 a ha : GradedCompletion 𝒜) : PowerSeries A) = 1 + monomial 1 a :=
  rfl

/-- The terms of the unit `1 + a`. -/
theorem component_onePlus (a : A) (ha : a ∈ 𝒜 1) (d : ℕ) :
    component 𝒜 d (onePlus 𝒜 a ha : GradedCompletion 𝒜) =
      if d = 0 then 1 else if d = 1 then a else 0 := by
  rw [component_apply, coe_onePlus, map_add, coeff_one, coeff_monomial]
  rcases d with _ | _ | d <;> simp

/-- The term of degree `d` of the inverse of the unit `1 + a` is `(-a) ^ d`. -/
theorem component_onePlus_inv (a : A) (ha : a ∈ 𝒜 1) (d : ℕ) :
    component 𝒜 d (((onePlus 𝒜 a ha)⁻¹ : (GradedCompletion 𝒜)ˣ) : GradedCompletion 𝒜) =
      (-a) ^ d :=
  coeff_mk d fun d => (-a) ^ d

/-- The unit `1 + a` is the sum of `1` and the homogeneous element `a` of degree one. -/
theorem onePlus_eq_one_add (a : A) (ha : a ∈ 𝒜 1) :
    (onePlus 𝒜 a ha : GradedCompletion 𝒜) = 1 + ofHomogeneous 𝒜 1 ⟨a, ha⟩ :=
  rfl

variable {𝒜}

/-- The product of two homogeneous elements of the completion is homogeneous. -/
theorem ofHomogeneous_mul {d e : ℕ} (a : 𝒜 d) (b : 𝒜 e) :
    ofHomogeneous 𝒜 d a * ofHomogeneous 𝒜 e b =
      ofHomogeneous 𝒜 (d + e) ⟨(a : A) * b, SetLike.mul_mem_graded a.2 b.2⟩ :=
  Subtype.ext (monomial_mul_monomial d e (a : A) (b : A))

/-- The unit of the completion is the homogeneous element `1` of degree zero. -/
theorem ofHomogeneous_zero_one :
    ofHomogeneous 𝒜 0 ⟨1, SetLike.GradedOne.one_mem⟩ = (1 : GradedCompletion 𝒜) :=
  Subtype.ext ((monomial_zero_eq_C_apply (1 : A)).trans (map_one C))

/-- Multiplying on the left by a series `1 + u` with `u` of degree one: the term of degree
`d + 1` of the product is the term of degree `d + 1` of the other factor plus `u` times its
term of degree `d`. -/
theorem component_succ_mul_of_component {x : GradedCompletion 𝒜} {u : A}
    (hx : ∀ d, component 𝒜 d x = if d = 0 then 1 else if d = 1 then u else 0)
    (y : GradedCompletion 𝒜) (d : ℕ) :
    component 𝒜 (d + 1) (x * y) = component 𝒜 (d + 1) y + u * component 𝒜 d y := by
  rw [component_mul, Finset.Nat.sum_antidiagonal_succ, hx 0, ite_eq_left rfl, one_mul,
    Finset.sum_eq_single (0, d)]
  · rw [hx (0 + 1), ite_eq_right (by omega), ite_eq_left rfl]
  · rintro ⟨p, q⟩ hp hne
    have hp0 : p ≠ 0 := fun h0 => by
      subst h0
      rw [Finset.HasAntidiagonal.mem_antidiagonal, zero_add] at hp
      exact hne (by rw [← hp])
    rw [hx (p + 1), ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)) h

end GradedCompletion

open GradedCompletion

namespace FreeGroup

variable (R : Type*) [CommRing R] (X : Type*)

/-- A variable is homogeneous of degree one. -/
theorem ι_mem_gradedPart_one (x : X) : FreeAlgebra.ι R x ∈ FreeAlgebra.gradedPart R X 1 := by
  rw [FreeAlgebra.gradedPart, pow_one]
  exact Submodule.subset_span ⟨x, rfl⟩

/-- The variable `X_x`, as an element of the algebra of power series in non-commuting
variables. -/
noncomputable def magnusVar (x : X) : GradedCompletion (FreeAlgebra.gradedPart R X) :=
  ofHomogeneous (FreeAlgebra.gradedPart R X) 1 ⟨FreeAlgebra.ι R x, ι_mem_gradedPart_one R X x⟩

/-- The Magnus expansion of a generator `x` is `1 + X_x`. -/
theorem magnus_of (x : X) :
    ((magnus R X (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
      GradedCompletion (FreeAlgebra.gradedPart R X)) = 1 + magnusVar R X x := by
  rw [magnus, lift_apply_of]
  rfl

/-- The terms of the Magnus expansion of a generator. -/
theorem component_magnus_of (x : X) (d : ℕ) :
    component (FreeAlgebra.gradedPart R X) d
        (magnus R X (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      if d = 0 then 1 else if d = 1 then FreeAlgebra.ι R x else 0 := by
  rw [magnus, lift_apply_of]
  exact component_onePlus _ _ _ d

/-- The Magnus expansion of the inverse of a generator `x` is
`1 - X_x + X_x ^ 2 - X_x ^ 3 + ⋯`. -/
theorem component_magnus_of_inv (x : X) (d : ℕ) :
    component (FreeAlgebra.gradedPart R X) d
        (magnus R X (of x)⁻¹ : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      (-FreeAlgebra.ι R x) ^ d := by
  rw [_root_.map_inv, magnus, lift_apply_of]
  exact component_onePlus_inv _ _ _ d

/-- The extension of the Magnus expansion to the group algebra of the free group, an algebra
homomorphism. -/
noncomputable def magnusAlg :
    MonoidAlgebra R (FreeGroup X) →ₐ[R] GradedCompletion (FreeAlgebra.gradedPart R X) :=
  MonoidAlgebra.lift R _ _ ((Units.coeHom _).comp (magnus R X))

/-- The extension of the Magnus expansion to the group algebra sends the multiple `r • g` of a
group element `g` to `r` times the Magnus expansion of `g`. -/
theorem magnusAlg_single (g : FreeGroup X) (r : R) :
    magnusAlg R X (MonoidAlgebra.single g r) =
      r • ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
        GradedCompletion (FreeAlgebra.gradedPart R X)) := by
  rw [magnusAlg, MonoidAlgebra.lift_single]
  rfl

/-- The extension to the group algebra is the linear extension of the Magnus expansion. -/
theorem linearCombination_magnus (x : MonoidAlgebra R (FreeGroup X)) :
    Finsupp.linearCombination R
        (fun g => ((magnus R X g : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
          GradedCompletion (FreeAlgebra.gradedPart R X))) x.coeff = magnusAlg R X x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [MonoidAlgebra.coeff_add, map_add, map_add, hy, hz]
  | single g r =>
    rw [magnusAlg_single, MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

/-- The extension sends `x - 1`, for a generator `x`, to the variable `X_x`. -/
theorem magnusAlg_of_sub_one (x : X) :
    magnusAlg R X (MonoidAlgebra.single (of x) 1 - 1) = magnusVar R X x := by
  rw [map_sub, _root_.map_one, magnusAlg_single, one_smul, magnus_of, add_sub_cancel_left]

/-- The term of degree zero of the extension is the augmentation. -/
theorem component_zero_magnusAlg (x : MonoidAlgebra R (FreeGroup X)) :
    component (FreeAlgebra.gradedPart R X) 0 (magnusAlg R X x) =
      algebraMap R (FreeAlgebra R X) (CatLib.GroupAlgebra.aug R (FreeGroup X) x) := by
  have h : (⟨⟨fun y => component (FreeAlgebra.gradedPart R X) 0 y, by simp⟩, fun a b => by
        simp⟩ : GradedCompletion (FreeAlgebra.gradedPart R X) →* FreeAlgebra R X).comp
        ((Units.coeHom _).comp (magnus R X)) = 1 := by
    apply FreeGroup.ext_hom
    intro a
    change component (FreeAlgebra.gradedPart R X) 0 (magnus R X (of a)).val = 1
    rw [component_magnus_of, ite_eq_left rfl]
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, map_add, hy, hz]
  | single g r =>
    rw [magnusAlg_single, map_smul, CatLib.GroupAlgebra.aug_single, Algebra.algebraMap_eq_smul_one]
    congr 1
    exact DFunLike.congr_fun h g

/-- The extension of the Magnus expansion sends the augmentation ideal to series without
constant term. -/
theorem magnusAlg_mem_degreeGE_one {x : MonoidAlgebra R (FreeGroup X)}
    (hx : x ∈ CatLib.GroupAlgebra.augSub R (FreeGroup X)) :
    magnusAlg R X x ∈ degreeGE (FreeAlgebra.gradedPart R X) 1 := by
  rw [mem_degreeGE]
  intro d hd
  obtain rfl : d = 0 := by omega
  rw [component_zero_magnusAlg, CatLib.GroupAlgebra.mem_augSub.mp hx, map_zero]

/-- The extension of the Magnus expansion sends the `n`-th power of the augmentation ideal to
series without terms of degree less than `n`. -/
theorem magnusAlg_mem_degreeGE {n : ℕ} {x : MonoidAlgebra R (FreeGroup X)}
    (hx : x ∈ CatLib.GroupAlgebra.augPow R (FreeGroup X) n) :
    magnusAlg R X x ∈ degreeGE (FreeAlgebra.gradedPart R X) n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [CatLib.GroupAlgebra.augPow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [_root_.map_mul, add_comm]
      exact mul_mem_degreeGE (magnusAlg_mem_degreeGE_one R X ha) (ih hb)
    · rw [map_add]
      exact add_mem ha hb

/-- The word in the variables with the given letters, as a homogeneous element of the free
algebra. -/
theorem prod_ι_mem_gradedPart (l : List X) :
    (l.map (FreeAlgebra.ι R)).prod ∈ FreeAlgebra.gradedPart R X l.length := by
  induction l with
  | nil => exact SetLike.GradedOne.one_mem
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact SetLike.mul_mem_graded (ι_mem_gradedPart_one R X x) ih

/-- A product of variables in the completion is the corresponding word, in its degree. -/
theorem prod_magnusVar (l : List X) :
    (l.map (magnusVar R X)).prod =
      ofHomogeneous (FreeAlgebra.gradedPart R X) l.length
        ⟨(l.map (FreeAlgebra.ι R)).prod, prod_ι_mem_gradedPart R X l⟩ := by
  induction l with
  | nil => exact ofHomogeneous_zero_one.symm
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, magnusVar, ofHomogeneous_mul]
    apply Subtype.ext
    simp [ofHomogeneous, add_comm]

/-- The extension of the Magnus expansion sends the product `(x₁ - 1) ⋯ (x_n - 1)`, for
generators `x_i`, to the word `X_{x₁} ⋯ X_{x_n}`. -/
theorem magnusAlg_prod_of_sub_one (l : List X) :
    magnusAlg R X (l.map fun x => MonoidAlgebra.single (of x) (1 : R) - 1).prod =
      ofHomogeneous (FreeAlgebra.gradedPart R X) l.length
        ⟨(l.map (FreeAlgebra.ι R)).prod, prod_ι_mem_gradedPart R X l⟩ := by
  rw [← prod_magnusVar, map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact magnusAlg_of_sub_one R X x

/-- The term of degree `n` of the image of `(x₁ - 1) ⋯ (x_n - 1)` is the word
`X_{x₁} ⋯ X_{x_n}`. -/
theorem component_magnusAlg_prod_of_sub_one (l : List X) :
    component (FreeAlgebra.gradedPart R X) l.length
        (magnusAlg R X (l.map fun x => MonoidAlgebra.single (of x) (1 : R) - 1).prod) =
      (l.map (FreeAlgebra.ι R)).prod := by
  rw [magnusAlg_prod_of_sub_one, component_ofHomogeneous_self]

end FreeGroup

end

section

/-!
## Truncated evaluation of a graded completion

An algebra map out of a graded algebra that vanishes on the graded pieces of degree at least `n`
extends to the graded completion: a series is sent to the sum of the images of its terms of
degree less than `n`. The extension is again an algebra homomorphism.
-/

namespace GradedCompletion

variable {R A S : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Semiring S] [Algebra R S]
variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- A double sum over the antidiagonals of the numbers below `n`, as a sum over the pairs of
numbers with sum below `n`. -/
theorem sum_range_sum_antidiagonal {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ × ℕ → M) :
    ∑ d ∈ Finset.range n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, f p =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n) with p.1 + p.2 < n, f p := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := Finset.range n)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
  refine Finset.sum_congr rfl fun d hd => Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range]
  rw [Finset.mem_range] at hd
  omega

/-- The evaluation of the series of a graded completion through an algebra map `φ` that
vanishes on the graded pieces of degree at least `n`: the sum of the images of the terms of
degree less than `n`. It is an algebra homomorphism. -/
noncomputable def truncEval (φ : A →ₐ[R] S) (n : ℕ) (hφ : ∀ d, n ≤ d → ∀ a ∈ 𝒜 d, φ a = 0) :
    GradedCompletion 𝒜 →ₐ[R] S where
  toFun y := ∑ d ∈ Finset.range n, φ (component 𝒜 d y)
  map_one' := by
    rcases n with _ | n
    · have h := hφ 0 le_rfl 1 SetLike.GradedOne.one_mem
      rw [map_one] at h
      rw [Finset.range_zero, Finset.sum_empty, h]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr n.succ_pos)]
      · rw [component_zero_one, map_one]
      · intro d _ hd
        rw [component_one, ite_eq_right hd, map_zero]
  map_mul' y z := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
      (Finset.range n ×ˢ Finset.range n) (fun p : ℕ × ℕ => p.1 + p.2 < n)]
    have h0 : ∑ p ∈ (Finset.range n ×ˢ Finset.range n) with ¬ p.1 + p.2 < n,
        φ (component 𝒜 p.1 y) * φ (component 𝒜 p.2 z) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [← map_mul]
      exact hφ _ (not_lt.mp (Finset.mem_filter.mp hp).2) _
        (SetLike.mul_mem_graded (component_mem _ y) (component_mem _ z))
    rw [h0, add_zero, ← sum_range_sum_antidiagonal]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [component_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ => map_mul φ _ _
  map_zero' := by simp
  map_add' y z := by simp [Finset.sum_add_distrib]
  commutes' r := by
    rcases n with _ | n
    · have h := hφ 0 le_rfl 1 SetLike.GradedOne.one_mem
      rw [map_one] at h
      rw [Finset.range_zero, Finset.sum_empty, Algebra.algebraMap_eq_smul_one, h, smul_zero]
    · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr n.succ_pos)]
      · rw [component_algebraMap, ite_eq_left rfl, AlgHom.commutes]
      · intro d _ hd
        rw [component_algebraMap, ite_eq_right hd, map_zero]

/-- The truncated evaluation of a series is the sum of the values of `φ` on its terms of degree
less than `n`. -/
theorem truncEval_apply (φ : A →ₐ[R] S) (n : ℕ) (hφ : ∀ d, n ≤ d → ∀ a ∈ 𝒜 d, φ a = 0)
    (y : GradedCompletion 𝒜) :
    truncEval φ n hφ y = ∑ d ∈ Finset.range n, φ (component 𝒜 d y) :=
  rfl

/-- The truncated evaluation vanishes on the series without terms of degree less than `n`. -/
theorem truncEval_eq_zero_of_mem_degreeGE (φ : A →ₐ[R] S) (n : ℕ)
    (hφ : ∀ d, n ≤ d → ∀ a ∈ 𝒜 d, φ a = 0) {y : GradedCompletion 𝒜} (hy : y ∈ degreeGE 𝒜 n) :
    truncEval φ n hφ y = 0 := by
  rw [truncEval_apply]
  refine Finset.sum_eq_zero fun d hd => ?_
  rw [mem_degreeGE.mp hy d (Finset.mem_range.mp hd), map_zero]

end GradedCompletion

end

section

/-!
## The Taylor formula and Magnus' theorem for free groups

In the group algebra of a free group, write `X_x = x - 1` for each generator `x`. Modulo the
`n`-th power of the augmentation ideal, every element of the group algebra is the value at
these `X_x` of the terms of degree less than `n` of its Magnus expansion (the Taylor formula).
It follows that an element lies in the `n`-th power of the augmentation ideal exactly when its
Magnus expansion has no terms of degree less than `n`.
-/

open GradedCompletion

namespace FreeGroup

variable (R : Type*) [CommRing R] (X : Type*)

/-- The algebra map from the free algebra to the group algebra of the free group that sends
the variable `X_x` to `x - 1`. -/
noncomputable def taylor : FreeAlgebra R X →ₐ[R] MonoidAlgebra R (FreeGroup X) :=
  FreeAlgebra.lift R fun x => MonoidAlgebra.single (of x) (1 : R) - 1

/-- The map `FreeGroup.taylor` sends the variable `X_x` to `x - 1`. -/
theorem taylor_ι (x : X) :
    taylor R X (FreeAlgebra.ι R x) = MonoidAlgebra.single (of x) (1 : R) - 1 :=
  FreeAlgebra.lift_ι_apply _ _

/-- Noncommutative polynomials that are homogeneous of degree `d` go to the `d`-th power of the
augmentation ideal. -/
theorem taylor_mem_augPow {d : ℕ} {a : FreeAlgebra R X} (ha : a ∈ FreeAlgebra.gradedPart R X d) :
    taylor R X a ∈ CatLib.GroupAlgebra.augPow R (FreeGroup X) d := by
  have h1 : Submodule.map (taylor R X).toLinearMap
      (Submodule.span R (Set.range (FreeAlgebra.ι R))) ≤ CatLib.GroupAlgebra.augSub R (FreeGroup X) := by
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change taylor R X (FreeAlgebra.ι R x) ∈ CatLib.GroupAlgebra.augSub R (FreeGroup X)
    rw [taylor_ι]
    exact CatLib.GroupAlgebra.single_sub_one_mem (of x)
  have h2 : ∀ e : ℕ, CatLib.GroupAlgebra.augSub R (FreeGroup X) ^ e ≤
      CatLib.GroupAlgebra.augPow R (FreeGroup X) e := by
    intro e
    induction e with
    | zero => exact le_top
    | succ e ih =>
      rw [pow_succ', CatLib.GroupAlgebra.augPow_succ]
      exact mul_le_mul' le_rfl ih
  have h3 := pow_le_pow_left' h1 d
  rw [← Submodule.map_pow] at h3
  exact h2 d (h3 (Submodule.mem_map_of_mem ha))

/-- The truncated evaluation of power series in non-commuting variables at `X_x = x - 1`,
with values in the group algebra of the free group modulo the `n`-th power of the augmentation
ideal. -/
noncomputable def truncTaylor (n : ℕ) :
    GradedCompletion (FreeAlgebra.gradedPart R X) →ₐ[R]
      MonoidAlgebra R (FreeGroup X) ⧸ MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n :=
  truncEval ((Ideal.Quotient.mkₐ R (MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n)).comp
    (taylor R X)) n fun d hd a ha => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      have h := CatLib.GroupAlgebra.augPow_antitone R (FreeGroup X) hd (taylor_mem_augPow R X ha)
      rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars] at h
      exact h

/-- The truncated evaluation of the Magnus expansion of a generator `x` is the class of `x`. -/
theorem truncTaylor_magnus_of (n : ℕ) (x : X) :
    truncTaylor R X n (magnus R X (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) =
      Ideal.Quotient.mk (MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n)
        (MonoidAlgebra.single (of x) (1 : R)) := by
  have hval : ∀ d, (Ideal.Quotient.mkₐ R (MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n)).comp
      (taylor R X) (component (FreeAlgebra.gradedPart R X) d
        (magnus R X (of x) : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ)) =
      Ideal.Quotient.mk (MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n)
        (if d = 0 then 1 else if d = 1 then MonoidAlgebra.single (of x) (1 : R) - 1 else 0) := by
    intro d
    rw [component_magnus_of, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    congr 1
    split_ifs
    · exact _root_.map_one _
    · exact taylor_ι R X x
    · exact map_zero _
  rw [truncTaylor, truncEval_apply, Finset.sum_congr rfl fun d _ => hval d, ← map_sum]
  rcases n with _ | _ | n
  · have : Subsingleton (MonoidAlgebra R (FreeGroup X) ⧸
        MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ 0) := by
      rw [Ideal.Quotient.subsingleton_iff, Submodule.pow_zero, Ideal.one_eq_top]
    exact Subsingleton.elim _ _
  · rw [Finset.sum_range_one, ite_eq_left rfl, eq_comm, Ideal.Quotient.eq, Submodule.pow_one]
    exact MonoidAlgebra.single_sub_one_mem_augmentationIdeal (of x)
  · congr 1
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : 2 ≤ n + 1 + 1))]
    · rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp
    · intro d _ hd
      rw [Finset.mem_range, not_lt] at hd
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Taylor formula.** The truncated evaluation of the Magnus expansion of an element of the
group algebra is its class modulo the `n`-th power of the augmentation ideal. -/
theorem truncTaylor_magnusAlg (n : ℕ) (y : MonoidAlgebra R (FreeGroup X)) :
    truncTaylor R X n (magnusAlg R X y) =
      Ideal.Quotient.mk (MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n) y := by
  have key : (truncTaylor R X n).comp (magnusAlg R X) =
      Ideal.Quotient.mkₐ R (MonoidAlgebra.augmentationIdeal R (FreeGroup X) ^ n) := by
    apply (MonoidAlgebra.lift R _ (FreeGroup X)).symm.injective
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidAlgebra.lift_symm_apply, MonoidAlgebra.lift_symm_apply, AlgHom.comp_apply,
      magnusAlg_single, one_smul, truncTaylor_magnus_of]
    rfl
  exact DFunLike.congr_fun key y

/-- **Magnus' theorem.** An element of the group algebra of a free group lies in the `n`-th
power of the augmentation ideal exactly when its Magnus expansion has no terms of degree less
than `n`. -/
theorem mem_augPow_iff_magnusAlg_mem_degreeGE {n : ℕ} {y : MonoidAlgebra R (FreeGroup X)} :
    y ∈ CatLib.GroupAlgebra.augPow R (FreeGroup X) n ↔
      magnusAlg R X y ∈ degreeGE (FreeAlgebra.gradedPart R X) n := by
  refine ⟨magnusAlg_mem_degreeGE R X, fun h => ?_⟩
  have h1 := truncTaylor_magnusAlg R X n y
  rw [truncTaylor, truncEval_eq_zero_of_mem_degreeGE _ _ _ h, eq_comm,
    Ideal.Quotient.eq_zero_iff_mem] at h1
  rw [← MonoidAlgebra.augmentationIdeal_pow_restrictScalars]
  exact h1

end FreeGroup

end

section

/-! ## The leading coefficient of a reduced word

The coefficient of the word `X_{a₁} ⋯ X_{a_k}` in the Magnus expansion of
`x_{a₁} ^ e₁ ⋯ x_{a_k} ^ e_k`, consecutive generators distinct, is `e₁ ⋯ e_k`. The expansion of
a power `x ^ e` is a series in `X_x` with constant term `1` and linear term `e X_x`, and a
word in which consecutive letters are distinct cannot begin with `X_x ^ 2`; so multiplying a
series on the left by the expansion of `x ^ e` changes the coefficient of such a word by `e`
times the coefficient of the word without its first letter, if that letter is `X_x`, and not at
all otherwise.
-/

open GradedCompletion

namespace FreeAlgebra

variable (R : Type*) [CommRing R] {X : Type*}

/-- The coefficient of the word `X_{v₁} ⋯ X_{v_k}` in a power series in non-commuting
variables: the coordinate of the term of degree `k` of the series on that word, in the basis of
the free algebra formed by the words. -/
noncomputable def wordCoeff (v : List X) (N : GradedCompletion (FreeAlgebra.gradedPart R X)) :
    R :=
  (basisFreeMonoid R X).repr (component (gradedPart R X) v.length N) (FreeMonoid.ofList v)

/-- The coefficient of the word `X_x v` in `X_x b` is the coefficient of `v` in `b`. -/
theorem repr_ι_mul_cons (x : X) (v : List X) (b : FreeAlgebra R X) :
    (basisFreeMonoid R X).repr (ι R x * b) (FreeMonoid.ofList (x :: v)) =
      (basisFreeMonoid R X).repr b (FreeMonoid.ofList v) := by
  have hι : equivMonoidAlgebraFreeMonoid (ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := lift_ι_apply _ _
  change (equivMonoidAlgebraFreeMonoid (ι R x * b)).coeff (FreeMonoid.ofList (x :: v)) =
    (equivMonoidAlgebraFreeMonoid b).coeff (FreeMonoid.ofList v)
  rw [map_mul, hι, MonoidAlgebra.coeff_single_mul_eq_mul_coeff (FreeMonoid.ofList v), one_mul]
  intro m _
  rw [FreeMonoid.ofList_cons]
  exact mul_right_inj _

/-- A word that does not begin with `X_x` has coefficient zero in `X_x b`. -/
theorem repr_ι_mul_of_ne (x : X) (v : List X) (hv : ∀ u, v ≠ x :: u) (b : FreeAlgebra R X) :
    (basisFreeMonoid R X).repr (ι R x * b) (FreeMonoid.ofList v) = 0 := by
  have hι : equivMonoidAlgebraFreeMonoid (ι R x) =
      MonoidAlgebra.single (FreeMonoid.of x) (1 : R) := lift_ι_apply _ _
  change (equivMonoidAlgebraFreeMonoid (ι R x * b)).coeff (FreeMonoid.ofList v) = 0
  rw [map_mul, hι]
  refine MonoidAlgebra.coeff_single_mul_of_forall_mul_ne _ _ fun d hd =>
    hv (FreeMonoid.toList d) ?_
  have h := congrArg FreeMonoid.toList hd
  simpa using h.symm

/-- The empty word has coefficient one in `1`. -/
theorem repr_one_nil : (basisFreeMonoid R X).repr 1 (FreeMonoid.ofList []) = 1 := by
  change (equivMonoidAlgebraFreeMonoid (1 : FreeAlgebra R X)).coeff (FreeMonoid.ofList []) = 1
  rw [map_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_same

end FreeAlgebra

namespace FreeGroup

open FreeAlgebra

variable {R : Type*} [CommRing R] {X : Type*}

/-- Multiplying on the left by the expansion of a generator `x` does not change the coefficient
of a word that does not begin with `X_x`. -/
theorem wordCoeff_magnus_of_mul_of_ne (x : X) (v : List X) (hv : ∀ u, v ≠ x :: u)
    (N : GradedCompletion (FreeAlgebra.gradedPart R X)) :
    wordCoeff R v (magnus R X (of x) * N) = wordCoeff R v N := by
  cases v with
  | nil =>
    rw [wordCoeff, wordCoeff, List.length_nil, component_zero_mul, component_magnus_of,
      ite_eq_left rfl, one_mul]
  | cons y v =>
    rw [wordCoeff, wordCoeff, List.length_cons,
      component_succ_mul_of_component (component_magnus_of R X x), map_add,
      Finsupp.add_apply, repr_ι_mul_of_ne R x _ hv, add_zero]

/-- Multiplying on the left by the expansion of a generator `x` adds to the coefficient of a
word `X_x v` the coefficient of `v`. -/
theorem wordCoeff_magnus_of_mul_cons (x : X) (v : List X)
    (N : GradedCompletion (FreeAlgebra.gradedPart R X)) :
    wordCoeff R (x :: v) (magnus R X (of x) * N) = wordCoeff R (x :: v) N + wordCoeff R v N := by
  rw [wordCoeff, wordCoeff, wordCoeff, List.length_cons,
    component_succ_mul_of_component (component_magnus_of R X x), map_add,
    Finsupp.add_apply, repr_ι_mul_cons]

/-- Multiplying on the left by the expansion of a power of a generator `x` does not change the
coefficient of a word that does not begin with `X_x`. -/
theorem wordCoeff_magnus_zpow_mul_of_ne (x : X) (v : List X) (hv : ∀ u, v ≠ x :: u) (e : ℤ)
    (N : GradedCompletion (FreeAlgebra.gradedPart R X)) :
    wordCoeff R v (magnus R X (of x ^ e) * N) = wordCoeff R v N := by
  have hinv : ∀ N : GradedCompletion (FreeAlgebra.gradedPart R X),
      wordCoeff R v (magnus R X (of x)⁻¹ * N) = wordCoeff R v N := fun N => by
    have h := wordCoeff_magnus_of_mul_of_ne x v hv
      (((magnus R X (of x)⁻¹ : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
        GradedCompletion (FreeAlgebra.gradedPart R X)) * N)
    rw [← mul_assoc, ← Units.val_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one,
      Units.val_one, one_mul] at h
    exact h.symm
  induction e using Int.induction_on generalizing N with
  | zero => rw [zpow_zero, _root_.map_one, Units.val_one, one_mul]
  | succ n ih =>
    rw [zpow_add_one, _root_.map_mul, Units.val_mul, mul_assoc, ih,
      wordCoeff_magnus_of_mul_of_ne x v hv]
  | pred n ih => rw [zpow_sub_one, _root_.map_mul, Units.val_mul, mul_assoc, ih, hinv]

/-- Multiplying on the left by the expansion of `x ^ e` adds to the coefficient of a word
`X_x v`, where `v` does not begin with `X_x`, the coefficient of `v` multiplied by `e`. -/
theorem wordCoeff_magnus_zpow_mul_cons (x : X) (v : List X) (hv : ∀ u, v ≠ x :: u) (e : ℤ)
    (N : GradedCompletion (FreeAlgebra.gradedPart R X)) :
    wordCoeff R (x :: v) (magnus R X (of x ^ e) * N) =
      wordCoeff R (x :: v) N + (e : R) * wordCoeff R v N := by
  have hv1 := fun N => wordCoeff_magnus_zpow_mul_of_ne (R := R) x v hv 1 N
  have hv2 := fun N => wordCoeff_magnus_zpow_mul_of_ne (R := R) x v hv (-1) N
  rw [zpow_one] at hv1
  rw [zpow_neg_one] at hv2
  have hinv : ∀ N : GradedCompletion (FreeAlgebra.gradedPart R X),
      wordCoeff R (x :: v) (magnus R X (of x)⁻¹ * N) =
        wordCoeff R (x :: v) N - wordCoeff R v N := fun N => by
    have h := wordCoeff_magnus_of_mul_cons x v
      (((magnus R X (of x)⁻¹ : (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) :
        GradedCompletion (FreeAlgebra.gradedPart R X)) * N)
    rw [← mul_assoc, ← Units.val_mul, ← _root_.map_mul, mul_inv_cancel, _root_.map_one,
      Units.val_one, one_mul, hv2] at h
    rw [h, add_sub_cancel_right]
  induction e using Int.induction_on generalizing N with
  | zero =>
    rw [zpow_zero, _root_.map_one, Units.val_one, one_mul, Int.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    rw [zpow_add_one, _root_.map_mul, Units.val_mul, mul_assoc, ih, wordCoeff_magnus_of_mul_cons,
      hv1]
    push_cast
    ring
  | pred n ih =>
    rw [zpow_sub_one, _root_.map_mul, Units.val_mul, mul_assoc, ih, hinv, hv2]
    push_cast
    ring

/-- A word in which consecutive letters are distinct has coefficient zero in the Magnus
expansion of a product of fewer powers of generators than the word has letters. -/
theorem wordCoeff_magnus_prod_zpow_eq_zero (l : List (X × ℤ)) (v : List X)
    (hv : v.IsChain (· ≠ ·)) (hl : l.length < v.length) :
    wordCoeff R v (magnus R X (l.map fun a => of a.1 ^ a.2).prod :
      (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = 0 := by
  induction l generalizing v with
  | nil =>
    rw [List.map_nil, List.prod_nil, _root_.map_one, Units.val_one, wordCoeff, component_one,
      ite_eq_right (by rw [List.length_nil] at hl; omega), map_zero, Finsupp.zero_apply]
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, _root_.map_mul, Units.val_mul]
    rw [List.length_cons] at hl
    cases v with
    | nil => simp at hl
    | cons y v =>
      rw [List.length_cons] at hl
      by_cases hy : y = a.1
      · subst hy
        have hv' : ∀ u, v ≠ a.1 :: u := by
          rintro u rfl
          exact (List.isChain_cons_cons.mp hv).1 rfl
        have hvt : v.IsChain (· ≠ ·) := hv.tail
        rw [wordCoeff_magnus_zpow_mul_cons _ _ hv', ih _ hv (by rw [List.length_cons]; omega),
          ih _ hvt (by omega), mul_zero, add_zero]
      · have hv' : ∀ u, y :: v ≠ a.1 :: u := fun u h => hy (List.cons.inj h).1
        rw [wordCoeff_magnus_zpow_mul_of_ne _ _ hv', ih _ hv (by rw [List.length_cons]; omega)]

/-- **The leading coefficient of a reduced word**: the Magnus expansion of
`x_{a₁} ^ e₁ ⋯ x_{a_k} ^ e_k`, consecutive generators distinct, contains the word
`X_{a₁} ⋯ X_{a_k}` with the coefficient `e₁ ⋯ e_k`. -/
theorem wordCoeff_magnus_prod_zpow (l : List (X × ℤ)) (hl : l.IsChain fun a b => a.1 ≠ b.1) :
    wordCoeff R (l.map Prod.fst) (magnus R X (l.map fun a => of a.1 ^ a.2).prod :
      (GradedCompletion (FreeAlgebra.gradedPart R X))ˣ) = ((l.map Prod.snd).prod : ℤ) := by
  induction l with
  | nil =>
    rw [List.map_nil, List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, _root_.map_one,
      Units.val_one, wordCoeff, List.length_nil, component_zero_one, repr_one_nil, Int.cast_one]
  | cons a l ih =>
    have hv' : ∀ u, l.map Prod.fst ≠ a.1 :: u := by
      intro u h
      cases l with
      | nil => simp at h
      | cons b l =>
        rw [List.map_cons] at h
        exact (List.isChain_cons_cons.mp hl).1 (List.cons.inj h).1.symm
    have hchain : (List.map Prod.fst (a :: l)).IsChain (· ≠ ·) := by
      rw [List.isChain_map]
      exact hl
    have hlt : l.IsChain fun a b => a.1 ≠ b.1 := hl.tail
    rw [List.map_cons, List.map_cons, List.prod_cons, _root_.map_mul, Units.val_mul,
      wordCoeff_magnus_zpow_mul_cons _ _ hv', ih hlt, ← List.map_cons,
      wordCoeff_magnus_prod_zpow_eq_zero l _ hchain (by simp), zero_add, List.map_cons,
      List.prod_cons, Int.cast_mul]

end FreeGroup

end

namespace FreeGroup

/-- The first square-free word read from the free product normal form separates
any nonidentity element from the identity in characteristic zero. -/
theorem magnus_injective (R : Type*) [CommRing R] [CharZero R] (α : Type*) :
    Function.Injective (magnus R α) := by
  classical
  rw [injective_iff_map_eq_one]
  intro w hw1
  by_contra hw
  set W := Monoid.CoprodI.Word.equiv (freeGroupEquivCoprodI w) with hWdef
  have hprod : W.prod = freeGroupEquivCoprodI w :=
    Monoid.CoprodI.Word.equiv.symm_apply_apply (freeGroupEquivCoprodI w)
  have hback : (freeGroupEquivCoprodI (ι := α)).symm W.prod = w := by
    rw [hprod, MulEquiv.symm_apply_apply]
  have hne : W.toList.length ≠ 0 := by
    intro h0
    apply hw
    have hnil : W.toList = [] := List.length_eq_zero_iff.mp h0
    have hW : W = Monoid.CoprodI.Word.empty := Monoid.CoprodI.Word.ext hnil
    rw [← hback, hW, Monoid.CoprodI.Word.prod_empty, _root_.map_one]
  let l := W.toList.map fun x => (x.1, freeGroupUnitEquivInt x.2)
  have hc : l.IsChain (fun a b => a.1 ≠ b.1) := by
    unfold l
    rw [List.isChain_map]
    exact W.chain_ne
  have hword : (l.map fun a => of a.1 ^ a.2).prod = w := by
    refine Eq.trans ?_ hback
    rw [Monoid.CoprodI.Word.prod, map_list_prod]
    simp only [l, List.map_map]
    congr 1
    refine List.map_congr_left fun ⟨i, m⟩ _ => ?_
    change of i ^ freeGroupUnitEquivInt m = (freeGroupEquivCoprodI (ι := α)).symm
      (Monoid.CoprodI.of (i := i) m)
    have hm : m = of () ^ freeGroupUnitEquivInt m :=
      (freeGroupUnitEquivInt.symm_apply_apply m).symm
    conv_rhs => rw [hm, map_zpow, map_zpow]
    simp [freeGroupEquivCoprodI]
  have hnz : (l.map Prod.snd).prod ≠ 0 := by
    apply List.prod_ne_zero
    simp only [l, List.map_map, List.mem_map, not_exists, not_and, Function.comp_apply]
    intro x hx he
    apply W.ne_one x hx
    rw [← freeGroupUnitEquivInt.symm_apply_apply x.2, he]
    rfl
  have h := wordCoeff_magnus_prod_zpow (R := R) l hc
  rw [hword, hw1, Units.val_one, FreeAlgebra.wordCoeff, GradedCompletion.component_one,
    ite_eq_right (by simpa [l] using hne), map_zero, Finsupp.zero_apply] at h
  exact hnz (Int.cast_eq_zero.mp h.symm)

end FreeGroup
