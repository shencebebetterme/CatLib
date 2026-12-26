/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.TensorPower
public import CatLib.FusionCategory.ModularExtension.Laws
public import CatLib.Modular.Vafa
public import CatLib.TensorCategory.DoubleBraidingScalar
public import CatLib.TensorCategory.UnitScalar
public import CatLib.TensorCategory.InvertibleSimple
public import CatLib.TensorCategory.ProdBraided.Laws
public import CatLib.TensorCategory.SimpleGroup.Laws
public import CatLib.Models.GradedVec.Scalar.SuperModels
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.CharAndCard
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Algebra.Ring.Units
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
open CatLib
/-! # Minimal modular extensions of super vector spaces: the structure theory -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

section Multiplicity

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

/-- In a semisimple locally finite category over an algebraically closed field, two objects
that receive spaces of morphisms of the same dimension from every simple object are
isomorphic. -/
theorem nonempty_iso_of_finrank_hom_eq {A B : C}
    (h : ∀ w : SimpleClass C, Module.finrank k (w.rep ⟶ A) = Module.finrank k (w.rep ⟶ B)) :
    Nonempty (A ≅ B) := by
  classical
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, _, hS, ⟨eA⟩⟩ :=
    HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose A)
  obtain ⟨m, T, _, hT, ⟨eB⟩⟩ :=
    HasSimpleBiproduct.exists_iso_biproduct (CatLib.HasSimpleBiproducts.decompose B)
  have hiff : ∀ (w : SimpleClass C) (X : C) [Simple X],
      SimpleClass.of X = w ↔ Nonempty (w.rep ≅ X) := by
    intro w X _
    rw [← SimpleClass.of_rep w, SimpleClass.of_eq_iff, SimpleClass.of_rep]
    exact ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
  have hcard : ∀ w : SimpleClass C, Fintype.card {i // SimpleClass.of (S i) = w} =
      Fintype.card {j // SimpleClass.of (T j) = w} := by
    intro w
    have h1 := Semisimple.finrank_hom_of_iso_biproduct (k := k) eA w.rep
    have h2 := Semisimple.finrank_hom_of_iso_biproduct (k := k) eB w.rep
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have e1 : (Finset.univ.filter fun i => SimpleClass.of (S i) = w) =
        Finset.univ.filter fun i => Nonempty (w.rep ≅ S i) :=
      Finset.filter_congr fun i _ => hiff w (S i)
    have e2 : (Finset.univ.filter fun j => SimpleClass.of (T j) = w) =
        Finset.univ.filter fun j => Nonempty (w.rep ≅ T j) :=
      Finset.filter_congr fun j _ => hiff w (T j)
    rw [e1, e2]
    have h3 := h w
    rw [h1, h2] at h3
    convert h3
  let σ : Fin n ≃ Fin m := Equiv.ofFiberEquiv (f := fun i => SimpleClass.of (S i))
    (g := fun j => SimpleClass.of (T j)) fun w => Fintype.equivOfCardEq (hcard w)
  have hσ : ∀ i, Nonempty (T (σ i) ≅ S i) := fun i =>
    (SimpleClass.of_eq_iff).1
      (Equiv.ofFiberEquiv_map (f := fun i => SimpleClass.of (S i))
        (g := fun j => SimpleClass.of (T j)) (fun w => Fintype.equivOfCardEq (hcard w)) i)
  exact ⟨eA ≪≫ biproduct.mapIso (fun i => (hσ i).some.symm) ≪≫ biproduct.reindex σ T ≪≫
    eB.symm⟩

end Multiplicity

section Structure

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [AdmitsFusion ℂ C]

omit [RightRigidCategory C] in
/-- In a braided fusion category, the double braiding of a simple object `X` with an object
`f` such that `f ⊗ f ≅ 𝟙` is a scalar of square one. -/
theorem exists_doubleBraiding_eq_smul_of_tensor_self_iso_unit {f : C} (e : f ⊗ f ≅ 𝟙_ C) (X : C)
    [Simple X] :
    ∃ c : ℂ, c * c = 1 ∧ (β_ X f).hom ≫ (β_ f X).hom = c • 𝟙 (X ⊗ f) := by
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have hinv : CatLib.IsTensorInvertible f := ⟨f, ⟨e⟩, ⟨e⟩⟩
  have := hinv.simple_tensor_right X
  obtain ⟨c, hc⟩ := exists_smul_id_eq (AdmitsLocallyFinite.bijective_algebraMap_end ℂ (X ⊗ f))
    ((β_ X f).hom ≫ (β_ f X).hom)
  refine ⟨c, ?_, hc.symm⟩
  have h2 := doubleBraiding_tensor_right_of_smul hc.symm hc.symm
  have h3 : (β_ X (f ⊗ f)).hom ≫ (β_ (f ⊗ f) X).hom = 𝟙 _ :=
    (Centralizes.unit_right X).of_iso_right e.symm
  rw [h3] at h2
  have hne : 𝟙 (X ⊗ (f ⊗ f)) ≠ 0 := by
    intro h0
    have i : X ≅ X ⊗ (f ⊗ f) := (ρ_ X).symm ≪≫ whiskerLeftIso X e.symm
    apply id_nonzero X
    rw [← i.hom_inv_id, ← Category.id_comp i.inv, h0, zero_comp, comp_zero]
  exact (smul_left_injective ℂ hne (by simpa using h2)).symm

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [AdmitsFusion ℂ C] in
/-- Morphisms into a binary biproduct: the dimension of the space of morphisms is the sum of
the dimensions for the two summands. -/
theorem finrank_hom_biprod (W X Y : C) [HasBinaryBiproduct X Y] [Module.Finite ℂ (W ⟶ X)]
    [Module.Finite ℂ (W ⟶ Y)] :
    Module.finrank ℂ (W ⟶ X ⊞ Y) = Module.finrank ℂ (W ⟶ X) + Module.finrank ℂ (W ⟶ Y) := by
  let E : (W ⟶ X ⊞ Y) ≃ₗ[ℂ] (W ⟶ X) × (W ⟶ Y) :=
    { toFun := fun g => (g ≫ biprod.fst, g ≫ biprod.snd)
      invFun := fun p => biprod.lift p.1 p.2
      map_add' := fun g g' => by simp [Preadditive.add_comp]
      map_smul' := fun a g => by simp [Linear.smul_comp]
      left_inv := fun g => by apply biprod.hom_ext <;> simp
      right_inv := fun p => by simp }
  rw [E.finrank_eq, Module.finrank_prod]

omit [RightRigidCategory C] [AdmitsFusion ℂ C] in
/-- If the double braiding of `X` and `Y` is a scalar, so is the double braiding of `Y` and
`X`, with the same scalar. -/
theorem doubleBraiding_symm_of_smul {X Y : C} {c : ℂ}
    (h : (β_ X Y).hom ≫ (β_ Y X).hom = c • 𝟙 (X ⊗ Y)) :
    (β_ Y X).hom ≫ (β_ X Y).hom = c • 𝟙 (Y ⊗ X) := by
  have h2 : (β_ Y X).hom ≫ (β_ X Y).hom =
      (β_ X Y).inv ≫ ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (β_ X Y).hom := by
    simp
  rw [h2, h, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- In a fusion category, let `f` be a simple object with `f ⊗ f ≅ 𝟙` and `a` a simple
object such that every simple object is isomorphic to `𝟙`, `f`, `a` or `f ⊗ a`, where `f` and
`a` are not isomorphic to `𝟙`, nor `a` to `f` or to `f ⊗ a`.  Then these four objects are
simple and pairwise non-isomorphic: they list the simple objects once each. -/
theorem four_simples_complete {f a : C} [Simple f] [Simple a] (e : f ⊗ f ≅ 𝟙_ C)
    (hne : IsEmpty (f ≅ 𝟙_ C)) (ha1 : IsEmpty (a ≅ 𝟙_ C)) (haf : IsEmpty (a ≅ f))
    (hfa : IsEmpty (f ⊗ a ≅ a))
    (hall : ∀ Y : C, Simple Y →
      Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨ Nonempty (Y ≅ f ⊗ a)) :
    (∀ i : Fin 4, Simple (![𝟙_ C, f, a, f ⊗ a] i)) ∧
      (∀ i j : Fin 4, Nonempty (![𝟙_ C, f, a, f ⊗ a] i ≅ ![𝟙_ C, f, a, f ⊗ a] j) → i = j) ∧
      ∀ X : C, Simple X → ∃ i : Fin 4, Nonempty (X ≅ ![𝟙_ C, f, a, f ⊗ a] i) := by
  have h1s : Simple (𝟙_ C) := AdmitsTensor.simple_unit ℂ C
  have hinv : CatLib.IsTensorInvertible f := ⟨f, ⟨e⟩, ⟨e⟩⟩
  have hsb : Simple (f ⊗ a) := hinv.simple_tensor a
  have hff : f ⊗ (f ⊗ a) ≅ a := (α_ f f a).symm ≪≫ whiskerRightIso e a ≪≫ λ_ a
  have hb1 : IsEmpty (f ⊗ a ≅ 𝟙_ C) :=
    ⟨fun i => haf.false (hff.symm ≪≫ whiskerLeftIso f i ≪≫ ρ_ f)⟩
  have hbf : IsEmpty (f ⊗ a ≅ f) :=
    ⟨fun i => ha1.false (hff.symm ≪≫ whiskerLeftIso f i ≪≫ e)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact h1s
    · exact (inferInstance : Simple f)
    · exact (inferInstance : Simple a)
    · exact hsb
  · intro i j ⟨u⟩
    fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact (hne.false u).elim
        | exact (hne.false u.symm).elim
        | exact (ha1.false u).elim
        | exact (ha1.false u.symm).elim
        | exact (haf.false u).elim
        | exact (haf.false u.symm).elim
        | exact (hfa.false u).elim
        | exact (hfa.false u.symm).elim
        | exact (hb1.false u).elim
        | exact (hb1.false u.symm).elim
        | exact (hbf.false u).elim
        | exact (hbf.false u.symm).elim
  · intro X hX
    rcases hall X hX with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩

end Structure

section GroupOfSimples

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- If the `k`-th tensor power of `X` is the unit object, so is every power with exponent a
multiple of `k`. -/
theorem nonempty_tensorPow_mul_iso_unit (X : C) {k : ℕ} (h : tensorPowerObject X k ≅ 𝟙_ C)
    (q : ℕ) : Nonempty (tensorPowerObject X (k * q) ≅ 𝟙_ C) := by
  induction q with
  | zero => exact ⟨Iso.refl _⟩
  | succ q ih =>
    obtain ⟨i⟩ := ih
    rw [Nat.mul_succ]
    exact ⟨tensorPowerSplit X (k * q) k ≪≫ (i ⊗ᵢ h) ≪≫ λ_ _⟩

/-- If the `k`-th tensor power of `X` is the unit object, the tensor powers of `X` depend only
on the exponent modulo `k`. -/
theorem nonempty_tensorPow_mod_iso (X : C) {k : ℕ} (h : tensorPowerObject X k ≅ 𝟙_ C) (n : ℕ) :
    Nonempty (tensorPowerObject X n ≅ tensorPowerObject X (n % k)) := by
  obtain ⟨i⟩ := nonempty_tensorPow_mul_iso_unit X h (n / k)
  have hn : tensorPowerObject X n = tensorPowerObject X (k * (n / k) + n % k) := by
    rw [Nat.div_add_mod]
  exact ⟨eqToIso hn ≪≫ tensorPowerSplit X _ _ ≪≫ whiskerRightIso i _ ≪≫ λ_ _⟩

/-- If the `k`-th tensor power of `X` is the unit object, the tensor powers of `X` with
exponents in `ℤ/k` multiply as the exponents add. -/
theorem nonempty_tensorPow_val_add (X : C) {k : ℕ} [NeZero k] (h : tensorPowerObject X k ≅ 𝟙_ C)
    (p q : ZMod k) :
    Nonempty (tensorPowerObject X p.val ⊗ tensorPowerObject X q.val ≅
      tensorPowerObject X (p + q).val) := by
  obtain ⟨i⟩ := nonempty_tensorPow_mod_iso X h (p.val + q.val)
  rw [ZMod.val_add]
  exact ⟨(tensorPowerSplit X p.val q.val).symm ≪≫ i⟩

/-- A family of objects indexed by a group is the group of simple objects as soon as it is
matched bijectively, up to isomorphism, with a list of the simple objects without repetition,
and turns products into tensor products, the group being finite and the unit object simple. -/
theorem isGroupOfSimples_of_complete [HasZeroMorphisms C] {G : Type*} [Group G] [Finite G]
    (h1 : Simple (𝟙_ C)) (x : G → C)
    {ι : Type*} (S : ι → C) (hS : ∀ i, Simple (S i))
    (hinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hsurj : ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) (π : G → ι)
    (hπ : Function.Bijective π) (hx : ∀ g, Nonempty (x g ≅ S (π g)))
    (hmul : ∀ g h, Nonempty (x g ⊗ x h ≅ x (g * h))) : IsGroupOfSimples x := by
  refine IsGroupOfSimples.of_simple_unit h1 (fun g => ?_) (fun X hX => ?_) hmul
  · obtain ⟨i⟩ := hx g
    have := hS (π g)
    exact Simple.of_iso i
  · obtain ⟨i, ⟨u⟩⟩ := hsurj X hX
    obtain ⟨g, rfl⟩ := hπ.2 i
    obtain ⟨w⟩ := hx g
    refine ⟨g, ⟨u ≪≫ w.symm⟩, fun g' ⟨u'⟩ => ?_⟩
    obtain ⟨w'⟩ := hx g'
    exact hπ.1 (hinj _ _ ⟨w'.symm ≪≫ u'.symm ≪≫ u⟩)

end GroupOfSimples

section PointedGroups

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [AdmitsFusion ℂ C]

/-- **The group of simple objects is cyclic of order four** when the simple objects are `𝟙`,
`f`, `a`, `f ⊗ a` with `f ⊗ f ≅ 𝟙` and `a ⊗ a ≅ f`: the tensor powers of `a` list them, and
`f` is the square of `a`. -/
theorem isGroupOfSimples_zmod_four {f a : C} [Simple f] [Simple a] (e : f ⊗ f ≅ 𝟙_ C)
    (hne : IsEmpty (f ≅ 𝟙_ C)) (ha1 : IsEmpty (a ≅ 𝟙_ C)) (haf : IsEmpty (a ≅ f))
    (hfa : IsEmpty (f ⊗ a ≅ a))
    (hall : ∀ Y : C, Simple Y →
      Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨ Nonempty (Y ≅ f ⊗ a))
    (eaa : a ⊗ a ≅ f) :
    IsGroupOfSimples (fun g : Multiplicative (ZMod 4) =>
        tensorPowerObject a (Multiplicative.toAdd g).val) ∧
      Nonempty (tensorPowerObject a (2 : ZMod 4).val ≅ f) := by
  obtain ⟨hS, hinj, hsurj⟩ := four_simples_complete e hne ha1 haf hfa hall
  have h2 : tensorPowerObject a 2 ≅ f := whiskerLeftIso a (ρ_ a) ≪≫ eaa
  have h4 : tensorPowerObject a 4 ≅ 𝟙_ C :=
    whiskerLeftIso a (whiskerLeftIso a h2) ≪≫ (α_ a a f).symm ≪≫ whiskerRightIso eaa f ≪≫ e
  have key : ∀ p : Fin 4, Nonempty (tensorPowerObject a p.val ≅
      ![𝟙_ C, f, a, f ⊗ a] ((![0, 2, 1, 3] : Fin 4 → Fin 4) p)) := by
    intro p
    fin_cases p
    · exact ⟨Iso.refl _⟩
    · exact ⟨ρ_ a⟩
    · exact ⟨h2⟩
    · exact ⟨whiskerLeftIso a h2 ≪≫ β_ a f⟩
  refine ⟨isGroupOfSimples_of_complete (AdmitsTensor.simple_unit ℂ C) _ _ hS hinj hsurj
    (fun g : Multiplicative (ZMod 4) => (![0, 2, 1, 3] : Fin 4 → Fin 4) (Multiplicative.toAdd g))
    (by decide) (fun g => key (Multiplicative.toAdd g))
    (fun g h => nonempty_tensorPow_val_add a h4 (Multiplicative.toAdd g) (Multiplicative.toAdd h)),
    ⟨h2⟩⟩

/-- **The group of simple objects is the Klein four-group** when the simple objects are `𝟙`,
`f`, `a`, `f ⊗ a` with `f ⊗ f ≅ 𝟙` and `a ⊗ a ≅ 𝟙`: the products of a power of `f` and a
power of `a` list them. -/
theorem isGroupOfSimples_klein {f a : C} [Simple f] [Simple a] (e : f ⊗ f ≅ 𝟙_ C)
    (hne : IsEmpty (f ≅ 𝟙_ C)) (ha1 : IsEmpty (a ≅ 𝟙_ C)) (haf : IsEmpty (a ≅ f))
    (hfa : IsEmpty (f ⊗ a ≅ a))
    (hall : ∀ Y : C, Simple Y →
      Nonempty (Y ≅ 𝟙_ C) ∨ Nonempty (Y ≅ f) ∨ Nonempty (Y ≅ a) ∨ Nonempty (Y ≅ f ⊗ a))
    (eaa : a ⊗ a ≅ 𝟙_ C) :
    IsGroupOfSimples (fun g : Multiplicative (ZMod 2 × ZMod 2) =>
        tensorPowerObject f (Multiplicative.toAdd g).1.val ⊗
          tensorPowerObject a (Multiplicative.toAdd g).2.val) ∧
      Nonempty (tensorPowerObject f (1 : ZMod 2).val ⊗ tensorPowerObject a (0 : ZMod 2).val ≅
        f) := by
  obtain ⟨hS, hinj, hsurj⟩ := four_simples_complete e hne ha1 haf hfa hall
  have hf2 : tensorPowerObject f 2 ≅ 𝟙_ C := whiskerLeftIso f (ρ_ f) ≪≫ e
  have ha2 : tensorPowerObject a 2 ≅ 𝟙_ C := whiskerLeftIso a (ρ_ a) ≪≫ eaa
  have key : ∀ p q : Fin 2, Nonempty (tensorPowerObject f p.val ⊗ tensorPowerObject a q.val ≅
      ![𝟙_ C, f, a, f ⊗ a] ((![![0, 2], ![1, 3]] : Fin 2 → Fin 2 → Fin 4) p q)) := by
    intro p q
    fin_cases p <;> fin_cases q
    · exact ⟨λ_ _⟩
    · exact ⟨λ_ _ ≪≫ ρ_ a⟩
    · exact ⟨ρ_ _ ≪≫ ρ_ f⟩
    · exact ⟨ρ_ f ⊗ᵢ ρ_ a⟩
  refine ⟨isGroupOfSimples_of_complete (AdmitsTensor.simple_unit ℂ C) _ _ hS hinj hsurj
    (fun g : Multiplicative (ZMod 2 × ZMod 2) =>
      (![![0, 2], ![1, 3]] : Fin 2 → Fin 2 → Fin 4) (Multiplicative.toAdd g).1
        (Multiplicative.toAdd g).2)
    (by decide) (fun g => key (Multiplicative.toAdd g).1 (Multiplicative.toAdd g).2)
    (fun g h => ?_), ⟨ρ_ _ ≪≫ ρ_ f⟩⟩
  obtain ⟨i₁⟩ := nonempty_tensorPow_val_add f hf2 (Multiplicative.toAdd g).1
    (Multiplicative.toAdd h).1
  obtain ⟨i₂⟩ := nonempty_tensorPow_val_add a ha2 (Multiplicative.toAdd g).2
    (Multiplicative.toAdd h).2
  exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) _ ≪≫ α_ _ _ _)
    ≪≫ (α_ _ _ _).symm ≪≫ (i₁ ⊗ᵢ i₂)⟩

end PointedGroups

section Fermion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] (ι : (SVec ℂ) ⥤ C) [ι.Braided]

omit [Preadditive C] [Linear ℂ C] in
/-- The image of the fermion under a monoidal functor squares to the unit object. -/
theorem nonempty_map_fermion_tensor_iso_unit :
    Nonempty (ι.obj (SVec.oddLine ℂ) ⊗ ι.obj (SVec.oddLine ℂ) ≅ 𝟙_ C) := by
  obtain ⟨e⟩ := Fermionic.oddLine.square
  exact ⟨Functor.Monoidal.μIso ι _ _ ≪≫ ι.mapIso e ≪≫ (Functor.Monoidal.εIso ι).symm⟩

omit [Linear ℂ C] in
/-- The image of the fermion under an additive braided functor has self-braiding `-1`. -/
theorem braiding_map_fermion [ι.Additive] :
    (β_ (ι.obj (SVec.oddLine ℂ)) (ι.obj (SVec.oddLine ℂ))).hom =
      -𝟙 (ι.obj (SVec.oddLine ℂ) ⊗ ι.obj (SVec.oddLine ℂ)) := by
  have h := Functor.Braided.braided (F := ι) (SVec.oddLine ℂ) (SVec.oddLine ℂ)
  rw [(SVec.oddLine_crossing ℂ), Functor.map_neg, CategoryTheory.Functor.map_id,
    Preadditive.comp_neg, Category.comp_id] at h
  have h2 := congrArg (fun t => t ≫ Functor.OplaxMonoidal.δ ι (SVec.oddLine ℂ) (SVec.oddLine ℂ)) h
  simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id, Preadditive.neg_comp] at h2
  exact h2.symm

variable {ι}

/-- The endomorphisms of the image of the fermion under a linear fully faithful functor are
the scalars. -/
theorem IsMinimalExtension.bijective_algebraMap_end_fermion (hι : IsMinimalExtension ι) :
    Function.Bijective (algebraMap ℂ (End (ι.obj (SVec.oddLine ℂ)))) := by
  have := hι.additive
  have := hι.linear
  have := hι.full
  have := hι.faithful
  have h := AdmitsLocallyFinite.bijective_algebraMap_end ℂ (SVec.oddLine ℂ)
  have hmap : Function.Bijective
      (fun f : End (SVec.oddLine ℂ) => End.of (ι.map f.asHom)) :=
    (End.linearEquiv (R := ℂ) (X := ι.obj (SVec.oddLine ℂ))).symm.bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful ι).map_bijective _ _).comp
        (End.linearEquiv (R := ℂ) (X := (SVec.oddLine ℂ))).bijective)
  have hcomp : (algebraMap ℂ (End (ι.obj (SVec.oddLine ℂ))) : ℂ → End (ι.obj (SVec.oddLine ℂ))) =
      (fun f : End (SVec.oddLine ℂ) => End.of (ι.map f.asHom)) ∘ algebraMap ℂ (End (SVec.oddLine ℂ)) := by
    funext a
    apply End.ext
    change _ = ι.map ((algebraMap ℂ (End (SVec.oddLine ℂ))) a).asHom
    simp only [algebraMap_end_apply, Functor.map_smul,
      CategoryTheory.Functor.map_id]
  rw [hcomp]
  exact hmap.comp h

/-- The image of the fermion in a minimal extension of super vector spaces is not isomorphic
to the unit object. -/
theorem IsMinimalExtension.isEmpty_fermion_iso_unit (hι : IsMinimalExtension ι) :
    IsEmpty (ι.obj (SVec.oddLine ℂ) ≅ 𝟙_ C) := by
  have := hι.full
  have := hι.faithful
  refine ⟨fun e => (SVec.oddLine_not_unit ℂ) ⟨?_⟩⟩
  exact ι.preimageIso (e ≪≫ Functor.Monoidal.εIso ι)

/-- In a minimal extension of super vector spaces inside a fusion category, a simple object
that centralizes the image of the fermion is the unit object or the image of the fermion. -/
theorem IsMinimalExtension.nonempty_iso_of_centralize_fermion [AdmitsFusion ℂ C]
    (hι : IsMinimalExtension ι) {X : C} (hX : Simple X)
    (h : Centralizes X (ι.obj (SVec.oddLine ℂ))) :
    Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ ι.obj (SVec.oddLine ℂ)) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts ℂ (C := (SVec ℂ))
  have := hι.additive
  have := AdmitsMultitensor.monoidalPreadditive (k := ℂ) (C := C)
  have key : ∀ Y : (SVec ℂ), ∃ (n : ℕ) (S : Fin n → (SVec ℂ)) (b : Bicone fun i => ι.obj (S i)),
      (∀ i, Nonempty (S i ≅ 𝟙_ (SVec ℂ)) ∨ Nonempty (S i ≅ (SVec.oddLine ℂ))) ∧
        Nonempty b.IsBilimit ∧ Nonempty (ι.obj Y ≅ b.pt) := by
    intro Y
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := CatLib.HasSimpleBiproducts.decompose Y
    exact ⟨n, S, ι.mapBicone b, fun i => have := hS i;
      SVec.simple_iso_unit_or_odd ℂ (S i), ⟨isBilimitOfPreserves ι hb⟩,
      ⟨ι.mapIso e⟩⟩
  have hcen : ∀ i : (SVec ℂ), (Nonempty (i ≅ 𝟙_ (SVec ℂ)) ∨ Nonempty (i ≅ (SVec.oddLine ℂ))) →
      Centralizes (ι.obj i) X := by
    rintro i (⟨⟨e⟩⟩ | ⟨⟨e⟩⟩)
    · exact (Centralizes.unit_left X).of_iso_left
        (Functor.Monoidal.εIso ι ≪≫ ι.mapIso e.symm)
    · exact h.symm.of_iso_left (ι.mapIso e.symm)
  have hmem : braidedCentralizer ((mugerCenter (SVec ℂ)).map ι) X := by
    rw [centralizer_iff]
    rintro Y' ⟨Y, -, ⟨e'⟩⟩
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := key Y
    exact (((Centralizes.of_isBilimit hb fun j => hcen (S j) (hS j)).of_iso_left
      (e.symm ≪≫ e')).symm)
  rw [hι.centralizer_map_mugerCenter] at hmem
  obtain ⟨Y, ⟨e'⟩⟩ := hmem
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := key Y
  obtain ⟨i, ⟨f⟩⟩ := exists_iso_of_simple_of_bicone b hb (e'.symm ≪≫ e)
  rcases hS i with ⟨⟨g⟩⟩ | ⟨⟨g⟩⟩
  · exact Or.inl ⟨f ≪≫ ι.mapIso g ≪≫ (Functor.Monoidal.εIso ι).symm⟩
  · exact Or.inr ⟨f ≪≫ ι.mapIso g⟩

end Fermion

end CatLib.TensorCategory
