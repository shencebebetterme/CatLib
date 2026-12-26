/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.RingTheory.FusionClosure
public import CatLib.CategoryTheory.Semisimple.MorphismFormula
public import CatLib.CategoryTheory.Semisimple.TensorClass
public import CatLib.TensorCategory.SplitSimple

@[expose] public section
open CatLib
/-!
# The fusion rules of a fusion category

Let `C` be a fusion category over a field `k` whose simple objects have scalar endomorphisms
(automatic when `k` is algebraically closed). No braiding is assumed. The fusion multiplicities
`N_{ab}^c = dim Hom(c, a ⊗ b)` of the chosen representatives of the classes of simple objects,
with the unit class and the dual class, satisfy the laws of a based ring:

* `CatLib.TensorCategory.finrank_hom_symm_of_split`: `dim Hom(A, B) = dim Hom(B, A)`;
* `CatLib.TensorCategory.finrank_hom_eq_sum_simpleClass`: the morphism formula
  `dim Hom(A, B) = ∑ a, dim Hom(A, a) * dim Hom(a, B)`;
* `CatLib.SimpleClass.fusionCoeff_unit_left`, `fusionCoeff_unit_right`: the unit class is a
  unit, `N_{1b}^c = δ_{bc} = N_{b1}^c`;
* `CatLib.SimpleClass.dual_dual_of_split`: passing to the dual class is an involution;
* `CatLib.SimpleClass.fusionCoeff_frobenius_of_split`: `N_{a* c}^b = N_{ab}^c`;
* `CatLib.SimpleClass.fusionCoeff_assoc_of_split`: associativity,
  `∑ u, N_{ab}^u N_{uc}^d = ∑ u, N_{bc}^u N_{au}^d`;
* `CatLib.SimpleClass.isFusionSystem_of_split`: together they form a
  `FusionClosure.IsFusionSystem`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace CatLib
open TensorCategory

section LocallyFinite

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

include k in
/-- In a locally finite semisimple linear category whose simple objects have scalar
endomorphisms, the spaces of morphisms between two objects, in the two directions, have the
same dimension. -/
theorem finrank_hom_symm_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (A B : C) :
    finrank k (A ⟶ B) = finrank k (B ⟶ A) := by
  let := AdmitsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  obtain ⟨E⟩ := nonempty_decomposition_out k B
  exact D.finrank_hom_symm E SimpleClass.homOrthogonal_out
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero

/-- The morphism formula in a locally finite semisimple linear category whose simple objects
have scalar endomorphisms and fall into finitely many classes: the dimension of `Hom(A, B)` is
the sum over the classes `a` of simple objects of `dim Hom(A, a) * dim Hom(a, B)`. -/
theorem finrank_hom_eq_sum_simpleClass [Fintype (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (A B : C) :
    finrank k (A ⟶ B)
      = ∑ a : SimpleClass C, finrank k (A ⟶ a.rep) * finrank k (a.rep ⟶ B) := by
  let := AdmitsLocallyFinite.toAbelian k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out k A
  exact D.finrank_hom_eq_sum_mul SimpleClass.homOrthogonal_out
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero B

omit [HasSimpleBiproducts C] in
/-- The space of morphisms between the chosen representatives of two classes of simple
objects with scalar endomorphisms has dimension `1` if the classes are equal and `0`
otherwise. -/
theorem _root_.CatLib.SimpleClass.finrank_hom_out [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a b : SimpleClass C) :
    finrank k (a.rep ⟶ b.rep) = if a = b then 1 else 0 := by
  let := AdmitsLocallyFinite.toAbelian k C
  exact finrank_hom_family SimpleClass.homOrthogonal_out
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero a b

end LocallyFinite

namespace SimpleClass

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

/-- The unit class is a left unit for the fusion multiplicities: `N_{1b}^c = δ_{bc}`. -/
theorem fusionCoeff_unit_left [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (b c : SimpleClass C) :
    fusionMultiplicity k (unit C k).rep b.rep c.rep = if b = c then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  rw [fusionMultiplicity, (Linear.homCongr k (Iso.refl c.rep)
    (whiskerRightIso e b.rep ≪≫ λ_ b.rep)).finrank_eq, finrank_hom_out k hsplit]
  exact if_congr eq_comm rfl rfl

/-- The unit class is a right unit for the fusion multiplicities: `N_{b1}^c = δ_{bc}`. -/
theorem fusionCoeff_unit_right [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (b c : SimpleClass C) :
    fusionMultiplicity k b.rep (unit C k).rep c.rep = if b = c then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  rw [fusionMultiplicity, (Linear.homCongr k (Iso.refl c.rep)
    (whiskerLeftIso b.rep e ≪≫ ρ_ b.rep)).finrank_eq, finrank_hom_out k hsplit]
  exact if_congr eq_comm rfl rfl

/-- The unit class occurs in the product of the classes `a` and `b` once if `b` is the dual
class of `a`, and not at all otherwise: `N_{ab}^1 = δ_{b, a*}`. -/
theorem fusionCoeff_unit_of_split [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a b : SimpleClass C) :
    fusionMultiplicity k a.rep b.rep (unit C k).rep = if b = dual k a then 1 else 0 := by
  let := AdmitsMultitensor.rigidCategory k C
  exact fusionCoeff_one_of_split k hsplit (unit C k) (nonempty_unit_out_iso k) (dual k)
    (fun a : SimpleClass C => ((a.rep)ᘁ : C)) (fun a => nonempty_dual_out_iso k a _) a b

/-- In a fusion category whose simple objects have scalar endomorphisms, passing to the dual
class is an involution of the set of classes of simple objects. No braiding is assumed. -/
theorem dual_dual_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a : SimpleClass C) :
    dual k (dual k a) = a := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_unit_out_iso k (C := C)
  obtain ⟨e'⟩ := nonempty_dual_out_iso k (dual k a) ((dual k a).rep)ᘁ
  have h1 := fusionCoeff_unit_of_split k hsplit a (dual k a)
  rw [ite_eq_left rfl, fusionMultiplicity, finrank_hom_symm_of_split k hsplit,
    (Linear.homCongr k (Iso.refl (a.rep ⊗ (dual k a).rep)) e).finrank_eq,
    (tensorRightHomLinearEquiv (k := k) a.rep (dual k a).rep ((dual k a).rep)ᘁ (𝟙_ C)).finrank_eq,
    (Linear.homCongr k (Iso.refl a.rep) (λ_ (((dual k a).rep)ᘁ : C) ≪≫ e'.symm)).finrank_eq,
    finrank_hom_out k hsplit] at h1
  by_contra hne
  rw [ite_eq_right fun h => hne h.symm] at h1
  exact zero_ne_one h1

/-- Frobenius reciprocity for the fusion multiplicities of a fusion category whose simple
objects have scalar endomorphisms: `N_{a* c}^b = N_{ab}^c`. No braiding is assumed. -/
theorem fusionCoeff_frobenius_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (a b c : SimpleClass C) :
    fusionMultiplicity k (dual k a).rep c.rep b.rep = fusionMultiplicity k a.rep b.rep c.rep := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨e⟩ := nonempty_dual_out_iso k a (a.rep)ᘁ
  rw [fusionMultiplicity, fusionMultiplicity,
    ← (tensorLeftHomLinearEquiv (k := k) c.rep a.rep (a.rep)ᘁ b.rep).finrank_eq,
    finrank_hom_symm_of_split k hsplit ((a.rep)ᘁ ⊗ c.rep) b.rep]
  exact (Linear.homCongr k (Iso.refl b.rep) (whiskerRightIso e c.rep)).finrank_eq

/-- Associativity of the fusion multiplicities of a fusion category whose simple objects have
scalar endomorphisms: both sides count the occurrences of `d` in `a ⊗ b ⊗ c`. -/
theorem fusionCoeff_assoc_of_split [Fintype (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (a b c d : SimpleClass C) :
    ∑ u : SimpleClass C, fusionMultiplicity k a.rep b.rep u.rep * fusionMultiplicity k u.rep c.rep d.rep
      = ∑ u : SimpleClass C, fusionMultiplicity k b.rep c.rep u.rep * fusionMultiplicity k a.rep u.rep d.rep := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hH := finrank_hom_eq_sum_simpleClass k hsplit (C := C)
  have h1 := finrank_hom_tensor_eq_sum (fun a : SimpleClass C => a.rep) hH
    (a.rep ⊗ b.rep) c.rep d
  have h2 := finrank_hom_tensor_eq_sum (fun a : SimpleClass C => a.rep) hH
    a.rep (b.rep ⊗ c.rep) d
  have h3 : finrank k (d.rep ⟶ (a.rep ⊗ b.rep) ⊗ c.rep)
      = finrank k (d.rep ⟶ a.rep ⊗ b.rep ⊗ c.rep) :=
    (Linear.homCongr k (Iso.refl d.rep) (α_ a.rep b.rep c.rep)).finrank_eq
  simp only [finrank_hom_out k hsplit, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
  simp only [fusionMultiplicity]
  rw [← h1, h3, h2, Finset.sum_eq_single a]
  · exact Finset.sum_congr rfl fun v _ => by rw [finrank_hom_out k hsplit, ite_eq_left rfl, one_mul]
  · intro u _ hu
    exact Finset.sum_eq_zero fun v _ => by
      rw [finrank_hom_out k hsplit, ite_eq_right hu, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The fusion multiplicities of a fusion category whose simple objects have scalar
endomorphisms, with the unit class and the dual class, form a fusion system. -/
theorem isFusionSystem_of_split [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    FusionClosure.IsFusionSystem
      (fun a b c : SimpleClass C => fusionMultiplicity k a.rep b.rep c.rep) (unit C k) (dual k) where
  assoc a b c d := fusionCoeff_assoc_of_split k hsplit a b c d
  one_left b c := fusionCoeff_unit_left k hsplit b c
  one_right b c := fusionCoeff_unit_right k hsplit b c
  dual_one a b := fusionCoeff_unit_of_split k hsplit a b
  dual_dual a := dual_dual_of_split k hsplit a
  frobenius a b c := fusionCoeff_frobenius_of_split k hsplit a b c

end SimpleClass

end CatLib
