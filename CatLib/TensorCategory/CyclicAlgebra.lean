/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import CatLib.TensorCategory.TensorPower
/-
The cyclic algebra of an object with a central trivialisation of a tensor power.
-/
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
open CatLib (tensorPowerObject tensorPowerShift tensorPowerSplit)
/-! # The cyclic algebra of an object with a central trivialisation of a tensor power -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

namespace CatLib.TensorCategory

namespace CyclicAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Action

variable {z M : C} (t : z ⊗ M ⟶ M)

/-- The action of the tensor powers of `z` on an object `M` with a morphism `t : z ⊗ M ⟶ M`:
the `n`-th power acts by applying `t` once for each factor, the innermost factor first. -/
def act : (n : ℕ) → (tensorPowerObject z n ⊗ M ⟶ M)
  | 0 => (λ_ M).hom
  | n + 1 => (α_ z (tensorPowerObject z n) M).hom ≫ z ◁ act n ≫ t

/-- Acting with `z` and then with `z^{⊗n}` is acting with `z^{⊗n}` and then with `z`, the
factors taken in the same order. -/
theorem whiskerLeft_comp_act (n : ℕ) :
    tensorPowerObject z n ◁ t ≫ act t n =
      (α_ (tensorPowerObject z n) z M).inv ≫ (tensorPowerShift z n).hom ▷ M ≫
        (α_ z (tensorPowerObject z n) M).hom ≫ z ◁ act t n ≫ t := by
  induction n with
  | zero =>
    change 𝟙_ C ◁ t ≫ (λ_ M).hom = (α_ (𝟙_ C) z M).inv ≫ ((λ_ z).hom ≫ (ρ_ z).inv) ▷ M ≫
      (α_ z (𝟙_ C) M).hom ≫ z ◁ (λ_ M).hom ≫ t
    rw [leftUnitor_naturality]
    monoidal
  | succ n ih =>
    change (z ⊗ tensorPowerObject z n) ◁ t ≫ (α_ z (tensorPowerObject z n) M).hom ≫ z ◁ act t n ≫ t =
      (α_ (z ⊗ tensorPowerObject z n) z M).inv ≫
        ((α_ z (tensorPowerObject z n) z).hom ≫ z ◁ (tensorPowerShift z n).hom) ▷ M ≫
        (α_ z (z ⊗ tensorPowerObject z n) M).hom ≫
        z ◁ ((α_ z (tensorPowerObject z n) M).hom ≫ z ◁ act t n ≫ t) ≫ t
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    monoidal

/-- A morphism `φ : z^{⊗n} ⟶ 𝟙` that is central, in the sense that `φ ⊗ z` and `z ⊗ φ` agree
up to the reassociation of `z^{⊗(n+1)}`, acts on every `M` compatibly with `t`. -/
theorem whiskerLeft_comp_whiskerRight_leftUnitor {n : ℕ} (φ : tensorPowerObject z n ⟶ 𝟙_ C)
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z n).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    tensorPowerObject z n ◁ t ≫ φ ▷ M ≫ (λ_ M).hom =
      (α_ (tensorPowerObject z n) z M).inv ≫ (tensorPowerShift z n).hom ▷ M ≫
        (α_ z (tensorPowerObject z n) M).hom ≫ z ◁ (φ ▷ M ≫ (λ_ M).hom) ≫ t := by
  have h1 : tensorPowerObject z n ◁ t ≫ φ ▷ M ≫ (λ_ M).hom =
      (α_ (tensorPowerObject z n) z M).inv ≫ (φ ▷ z ≫ (λ_ z).hom) ▷ M ≫ t := by
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    monoidal
  have h2 : (α_ (tensorPowerObject z n) z M).inv ≫ (tensorPowerShift z n).hom ▷ M ≫
      (α_ z (tensorPowerObject z n) M).hom ≫ z ◁ (φ ▷ M ≫ (λ_ M).hom) ≫ t =
      (α_ (tensorPowerObject z n) z M).inv ≫
        ((tensorPowerShift z n).hom ≫ z ◁ φ ≫ (ρ_ z).hom) ▷ M ≫ t := by
    monoidal
  rw [h1, h2, hφ]

end Action

section Algebra

variable [Preadditive C] [MonoidalPreadditive C] [HasFiniteBiproducts C]
  (z : C) (m : ℕ) (φ : tensorPowerObject z (m + 1) ⟶ 𝟙_ C)

/-- The sum of the tensor powers `z^{⊗i}`, `i ≤ m`. -/
noncomputable def obj : C := ⨁ fun i : Fin (m + 1) => tensorPowerObject z i

/-- The inclusion of the `i`-th tensor power. -/
noncomputable def incl (i : Fin (m + 1)) : tensorPowerObject z i ⟶ obj z m :=
  biproduct.ι (fun i : Fin (m + 1) => tensorPowerObject z i) i

/-- The projection onto the `i`-th tensor power. -/
noncomputable def proj (i : Fin (m + 1)) : obj z m ⟶ tensorPowerObject z i :=
  biproduct.π (fun i : Fin (m + 1) => tensorPowerObject z i) i

/-- The unit: the inclusion of the summand of index `0`, which is the unit object. -/
noncomputable def unit : 𝟙_ C ⟶ obj z m := incl z m 0

omit [MonoidalPreadditive C] in
@[reassoc (attr := simp)]
theorem incl_proj_self (i : Fin (m + 1)) : incl z m i ≫ proj z m i = 𝟙 _ :=
  biproduct.ι_π_self (fun i : Fin (m + 1) => tensorPowerObject z i) i

omit [MonoidalPreadditive C] in
@[reassoc]
theorem incl_proj_ne {i j : Fin (m + 1)} (h : i ≠ j) : incl z m i ≫ proj z m j = 0 :=
  biproduct.ι_π_ne (fun i : Fin (m + 1) => tensorPowerObject z i) h

omit [MonoidalPreadditive C] in
theorem sum_proj_incl : ∑ i, proj z m i ≫ incl z m i = 𝟙 (obj z m) :=
  biproduct.total (f := fun i : Fin (m + 1) => tensorPowerObject z i)

/-- Morphisms out of `X ⊗ A` are determined by their restrictions to the summands. -/
theorem hom_ext_whiskerLeft {X Y : C} {f g : X ⊗ obj z m ⟶ Y}
    (h : ∀ i, X ◁ incl z m i ≫ f = X ◁ incl z m i ≫ g) : f = g := by
  have key : ∀ u : X ⊗ obj z m ⟶ Y, u = ∑ i, X ◁ proj z m i ≫ X ◁ incl z m i ≫ u := fun u => by
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc]
    rw [← Preadditive.sum_comp, ← whiskerLeft_sum, sum_proj_incl,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [key f, key g]
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- The component of the shift on the `i`-th summand: the inclusion of the next summand, and
on the last summand the morphism `φ` followed by the inclusion of the summand of index `0`. -/
noncomputable def shiftComp : (i : Fin (m + 1)) → (z ⊗ tensorPowerObject z i ⟶ obj z m) :=
  Fin.lastCases (motive := fun i => (z ⊗ tensorPowerObject z i ⟶ obj z m)) (φ ≫ unit z m)
    (fun i => incl z m i.succ)

omit [MonoidalPreadditive C] in
theorem shiftComp_last : shiftComp z m φ (Fin.last m) = φ ≫ unit z m :=
  Fin.lastCases_last (motive := fun i => (z ⊗ tensorPowerObject z i ⟶ obj z m))

omit [MonoidalPreadditive C] in
theorem shiftComp_castSucc (i : Fin m) : shiftComp z m φ i.castSucc = incl z m i.succ :=
  Fin.lastCases_castSucc (motive := fun i => (z ⊗ tensorPowerObject z i ⟶ obj z m)) i

/-- The shift `z ⊗ A ⟶ A`: multiplication by the generator. -/
noncomputable def shift : z ⊗ obj z m ⟶ obj z m :=
  ∑ i, z ◁ proj z m i ≫ shiftComp z m φ i

omit [MonoidalPreadditive C] in
theorem shift_eq : shift z m φ = ∑ i, z ◁ proj z m i ≫ shiftComp z m φ i := rfl

theorem whiskerLeft_incl_shift (i : Fin (m + 1)) :
    z ◁ incl z m i ≫ shift z m φ = shiftComp z m φ i := by
  rw [shift_eq, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, incl_proj_self,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · intro j _ hj
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, incl_proj_ne z m (Ne.symm hj),
      MonoidalPreadditive.whiskerLeft_zero, zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- The powers of the generator: the morphism `z^{⊗n} ⟶ A` for every `n`. -/
noncomputable def pow : (n : ℕ) → (tensorPowerObject z n ⟶ obj z m)
  | 0 => unit z m
  | n + 1 => z ◁ pow n ≫ shift z m φ

/-- The first powers of the generator are the inclusions of the summands. -/
theorem pow_val (i : Fin (m + 1)) : pow z m φ i = incl z m i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    change z ◁ pow z m φ i.castSucc ≫ shift z m φ = incl z m i.succ
    rw [ih, whiskerLeft_incl_shift, shiftComp_castSucc]

/-- The power of the generator of exponent `m + 1` is `φ`, followed by the unit. -/
theorem pow_last : pow z m φ (m + 1) = φ ≫ unit z m := by
  change z ◁ pow z m φ (Fin.last m) ≫ shift z m φ = _
  rw [pow_val, whiskerLeft_incl_shift, shiftComp_last]

omit [MonoidalPreadditive C] in
/-- The orbit of the unit under the action of the tensor powers of `z` by the shift: the
powers of the generator. -/
theorem whiskerLeft_unit_act (n : ℕ) :
    tensorPowerObject z n ◁ unit z m ≫ act (shift z m φ) n =
      (ρ_ (tensorPowerObject z n)).hom ≫ pow z m φ n := by
  induction n with
  | zero =>
    change 𝟙_ C ◁ unit z m ≫ (λ_ (obj z m)).hom = (ρ_ (𝟙_ C)).hom ≫ unit z m
    rw [leftUnitor_naturality, unitors_equal]
  | succ n ih =>
    change (z ⊗ tensorPowerObject z n) ◁ unit z m ≫ (α_ z (tensorPowerObject z n) (obj z m)).hom ≫
      z ◁ act (shift z m φ) n ≫ shift z m φ =
      (ρ_ (z ⊗ tensorPowerObject z n)).hom ≫ z ◁ pow z m φ n ≫ shift z m φ
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih,
      MonoidalCategory.whiskerLeft_comp_assoc, rightUnitor_tensor_hom, Category.assoc]

omit [MonoidalPreadditive C] in
/-- How a morphism `θ` that commutes with the shift acts on the next power of the generator. -/
theorem whiskerLeft_pow_succ_comp {N : ℕ} (θ : tensorPowerObject z N ⊗ obj z m ⟶ obj z m)
    (hθ : tensorPowerObject z N ◁ shift z m φ ≫ θ = (α_ (tensorPowerObject z N) z (obj z m)).inv ≫
      (tensorPowerShift z N).hom ▷ obj z m ≫ (α_ z (tensorPowerObject z N) (obj z m)).hom ≫
        z ◁ θ ≫ shift z m φ) (n : ℕ) :
    tensorPowerObject z N ◁ pow z m φ (n + 1) ≫ θ =
      (α_ (tensorPowerObject z N) z (tensorPowerObject z n)).inv ≫ (tensorPowerShift z N).hom ▷ tensorPowerObject z n ≫
        (α_ z (tensorPowerObject z N) (tensorPowerObject z n)).hom ≫
          z ◁ (tensorPowerObject z N ◁ pow z m φ n ≫ θ) ≫ shift z m φ := by
  change tensorPowerObject z N ◁ (z ◁ pow z m φ n ≫ shift z m φ) ≫ θ = _
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hθ, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc]

/-- Two morphisms `z^{⊗N} ⊗ A ⟶ A` that commute with the shift and agree on the unit are
equal. -/
theorem eq_of_whiskerLeft_shift_comp {N : ℕ} {θ θ' : tensorPowerObject z N ⊗ obj z m ⟶ obj z m}
    (hθ : tensorPowerObject z N ◁ shift z m φ ≫ θ = (α_ (tensorPowerObject z N) z (obj z m)).inv ≫
      (tensorPowerShift z N).hom ▷ obj z m ≫ (α_ z (tensorPowerObject z N) (obj z m)).hom ≫
        z ◁ θ ≫ shift z m φ)
    (hθ' : tensorPowerObject z N ◁ shift z m φ ≫ θ' = (α_ (tensorPowerObject z N) z (obj z m)).inv ≫
      (tensorPowerShift z N).hom ▷ obj z m ≫ (α_ z (tensorPowerObject z N) (obj z m)).hom ≫
        z ◁ θ' ≫ shift z m φ)
    (h : tensorPowerObject z N ◁ unit z m ≫ θ = tensorPowerObject z N ◁ unit z m ≫ θ') : θ = θ' := by
  have key : ∀ n : ℕ, tensorPowerObject z N ◁ pow z m φ n ≫ θ = tensorPowerObject z N ◁ pow z m φ n ≫ θ' := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [whiskerLeft_pow_succ_comp z m φ θ hθ, whiskerLeft_pow_succ_comp z m φ θ' hθ', ih]
  refine hom_ext_whiskerLeft z m fun i => ?_
  rw [← pow_val z m φ i]
  exact key i

/-- The action of the power of exponent `m + 1` is multiplication by `φ`, when `φ` is
central. -/
theorem act_shift_last
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    act (shift z m φ) (m + 1) = φ ▷ obj z m ≫ (λ_ (obj z m)).hom := by
  refine eq_of_whiskerLeft_shift_comp z m φ (whiskerLeft_comp_act _ _)
    (whiskerLeft_comp_whiskerRight_leftUnitor _ φ hφ) ?_
  rw [whiskerLeft_unit_act, pow_last, whisker_exchange_assoc, leftUnitor_naturality,
    unitors_equal, rightUnitor_naturality_assoc]

/-- The multiplication of the cyclic algebra: the summand `z^{⊗i}` acts by the `i`-th
iterate of the shift. -/
noncomputable def mul : obj z m ⊗ obj z m ⟶ obj z m :=
  ∑ i : Fin (m + 1), proj z m i ▷ obj z m ≫ act (shift z m φ) i

omit [MonoidalPreadditive C] in
theorem mul_eq :
    mul z m φ = ∑ i : Fin (m + 1), proj z m i ▷ obj z m ≫ act (shift z m φ) i := rfl

theorem incl_whiskerRight_mul (i : Fin (m + 1)) :
    incl z m i ▷ obj z m ≫ mul z m φ = act (shift z m φ) i := by
  rw [mul_eq, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [← comp_whiskerRight_assoc, incl_proj_self, id_whiskerRight, Category.id_comp]
  · intro j _ hj
    rw [← comp_whiskerRight_assoc, incl_proj_ne z m (Ne.symm hj),
      MonoidalPreadditive.zero_whiskerRight, zero_comp]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem unit_whiskerRight_mul : unit z m ▷ obj z m ≫ mul z m φ = (λ_ (obj z m)).hom :=
  incl_whiskerRight_mul z m φ 0

theorem shiftComp_whiskerRight_mul
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom)
    (i : Fin (m + 1)) :
    shiftComp z m φ i ▷ obj z m ≫ mul z m φ = act (shift z m φ) (i + 1) := by
  induction i using Fin.lastCases with
  | last =>
    rw [shiftComp_last]
    change (φ ≫ unit z m) ▷ obj z m ≫ mul z m φ = act (shift z m φ) (m + 1)
    rw [comp_whiskerRight_assoc, unit_whiskerRight_mul, act_shift_last z m φ hφ]
  | cast i =>
    rw [shiftComp_castSucc]
    exact incl_whiskerRight_mul z m φ i.succ

/-- Multiplying by the generator and then by an element is multiplying by the product. -/
theorem shift_whiskerRight_mul
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    shift z m φ ▷ obj z m ≫ mul z m φ =
      (α_ z (obj z m) (obj z m)).hom ≫ z ◁ mul z m φ ≫ shift z m φ := by
  have h1 : shift z m φ ▷ obj z m ≫ mul z m φ =
      ∑ i : Fin (m + 1), (z ◁ proj z m i) ▷ obj z m ≫ act (shift z m φ) (i + 1) := by
    conv_lhs => rw [shift_eq]
    rw [sum_whiskerRight, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun i _ => by
      rw [comp_whiskerRight, Category.assoc, shiftComp_whiskerRight_mul z m φ hφ]
  have h2 : (α_ z (obj z m) (obj z m)).hom ≫ z ◁ mul z m φ ≫ shift z m φ =
      ∑ i : Fin (m + 1), (z ◁ proj z m i) ▷ obj z m ≫ act (shift z m φ) (i + 1) := by
    rw [mul_eq, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← associator_naturality_middle_assoc]
      rfl
  rw [h1, h2]

/-- Acting on a product is acting on its first factor. -/
theorem act_whiskerRight_mul
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) (n : ℕ) :
    act (shift z m φ) n ▷ obj z m ≫ mul z m φ =
      (α_ (tensorPowerObject z n) (obj z m) (obj z m)).hom ≫ tensorPowerObject z n ◁ mul z m φ ≫
        act (shift z m φ) n := by
  induction n with
  | zero =>
    change (λ_ (obj z m)).hom ▷ obj z m ≫ mul z m φ =
      (α_ (𝟙_ C) (obj z m) (obj z m)).hom ≫ 𝟙_ C ◁ mul z m φ ≫ (λ_ (obj z m)).hom
    rw [leftUnitor_naturality]
    monoidal
  | succ n ih =>
    change ((α_ z (tensorPowerObject z n) (obj z m)).hom ≫ z ◁ act (shift z m φ) n ≫
        shift z m φ) ▷ obj z m ≫ mul z m φ =
      (α_ (z ⊗ tensorPowerObject z n) (obj z m) (obj z m)).hom ≫ (z ⊗ tensorPowerObject z n) ◁ mul z m φ ≫
        (α_ z (tensorPowerObject z n) (obj z m)).hom ≫ z ◁ act (shift z m φ) n ≫ shift z m φ
    rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      shift_whiskerRight_mul z m φ hφ, associator_naturality_middle_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ih, associator_naturality_right_assoc]
    monoidal

theorem mul_assoc
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    mul z m φ ▷ obj z m ≫ mul z m φ =
      (α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ ≫ mul z m φ := by
  calc mul z m φ ▷ obj z m ≫ mul z m φ
      = (∑ i : Fin (m + 1), proj z m i ▷ obj z m ≫ act (shift z m φ) i) ▷ obj z m ≫
          mul z m φ := rfl
    _ = ∑ i : Fin (m + 1), (proj z m i ▷ obj z m) ▷ obj z m ≫
          (α_ (tensorPowerObject z i) (obj z m) (obj z m)).hom ≫ tensorPowerObject z i ◁ mul z m φ ≫
            act (shift z m φ) i := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by
          rw [comp_whiskerRight, Category.assoc, act_whiskerRight_mul z m φ hφ]
    _ = ∑ i : Fin (m + 1), (α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ ≫
          proj z m i ▷ obj z m ≫ act (shift z m φ) i :=
        Finset.sum_congr rfl fun i _ => by
          rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]
    _ = (α_ (obj z m) (obj z m) (obj z m)).hom ≫ obj z m ◁ mul z m φ ≫
          ∑ i : Fin (m + 1), proj z m i ▷ obj z m ≫ act (shift z m φ) i := by
        rw [Preadditive.comp_sum, Preadditive.comp_sum]

theorem whiskerLeft_unit_mul : obj z m ◁ unit z m ≫ mul z m φ = (ρ_ (obj z m)).hom := by
  calc obj z m ◁ unit z m ≫ mul z m φ
      = ∑ i : Fin (m + 1), obj z m ◁ unit z m ≫ proj z m i ▷ obj z m ≫
          act (shift z m φ) i := by
        rw [mul_eq, Preadditive.comp_sum]
    _ = ∑ i : Fin (m + 1), (ρ_ (obj z m)).hom ≫ proj z m i ≫ incl z m i :=
        Finset.sum_congr rfl fun i _ => by
          rw [whisker_exchange_assoc, whiskerLeft_unit_act, pow_val,
            rightUnitor_naturality_assoc]
    _ = (ρ_ (obj z m)).hom := by
        rw [← Preadditive.comp_sum, sum_proj_incl, Category.comp_id]

/-- The cyclic algebra `𝟙 ⊕ z ⊕ ⋯ ⊕ z^{⊗m}` of a central morphism `φ : z^{⊗(m+1)} ⟶ 𝟙`, as a
monoid object structure on `obj z m`. -/
@[reducible] noncomputable def monObj
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    MonObj (obj z m) where
  one := unit z m
  mul := mul z m φ
  one_mul := unit_whiskerRight_mul z m φ
  mul_one := whiskerLeft_unit_mul z m φ
  mul_assoc := mul_assoc z m φ hφ

/-- The cyclic algebra of a central morphism `φ : z^{⊗(m+1)} ⟶ 𝟙`, as a monoid object. -/
noncomputable def mon
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) : Mon C :=
  letI := monObj z m φ hφ
  ⟨obj z m⟩

/-- The generator of the cyclic algebra: the image of the unit under the shift.  For `m ≥ 1`
it is the inclusion of the summand `z`. -/
noncomputable def gen : z ⟶ obj z m := (ρ_ z).inv ≫ z ◁ unit z m ≫ shift z m φ

omit [MonoidalPreadditive C] in
theorem rightUnitor_hom_gen : (ρ_ z).hom ≫ gen z m φ = pow z m φ 1 :=
  Iso.hom_inv_id_assoc _ _

/-- Multiplication by the generator is the shift. -/
theorem gen_whiskerRight_mul
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) :
    gen z m φ ▷ obj z m ≫ mul z m φ = shift z m φ := by
  rw [gen, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    shift_whiskerRight_mul z m φ hφ, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, unit_whiskerRight_mul, triangle_assoc,
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The powers of the generator are its powers for the multiplication. -/
theorem pow_succ_eq_tensorHom_mul
    (hφ : φ ▷ z ≫ (λ_ z).hom = (tensorPowerShift z (m + 1)).hom ≫ z ◁ φ ≫ (ρ_ z).hom) (n : ℕ) :
    pow z m φ (n + 1) = (gen z m φ ⊗ₘ pow z m φ n) ≫ mul z m φ := by
  rw [tensorHom_def', Category.assoc, gen_whiskerRight_mul z m φ hφ]
  rfl

end Algebra

end CyclicAlgebra

end CatLib.TensorCategory
