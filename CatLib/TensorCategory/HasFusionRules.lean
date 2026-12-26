/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.FusionRules.Properties
public import CatLib.TensorCategory.LocallyFinite.Properties
public import CatLib.TensorCategory.FusionRules

@[expose] public section
open CatLib
/-! # Categories realising fusion rules: consequences -/

namespace CatLib.TensorCategory

namespace RealisesFusionRules

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u t t'

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {ι : Type t} [Zero ι] {N : ι → ι → ι → ℕ} {L : ι → C}

/-- The object labelled `0` is isomorphic to the unit object. -/
theorem unit_iso (h : RealisesFusionRules k N L) : Nonempty (L 0 ≅ 𝟙_ C) :=
  h.1

/-- The labelled objects are simple. -/
theorem simple (h : RealisesFusionRules k N L) (i : ι) : Simple (L i) :=
  h.2.1 i

/-- Labelled objects with different labels are not isomorphic. -/
theorem eq_of_iso (h : RealisesFusionRules k N L) {i j : ι} (e : L i ≅ L j) : i = j :=
  h.2.2.1 i j ⟨e⟩

/-- Every simple object is isomorphic to a labelled object. -/
theorem exists_iso (h : RealisesFusionRules k N L) (X : C) [hX : Simple X] :
    ∃ i, Nonempty (X ≅ L i) :=
  h.2.2.2.1 X hX

/-- The fusion multiplicities of the labelled objects are the given numbers. -/
theorem fusionCoeff_eq (h : RealisesFusionRules k N L) (i j l : ι) :
    fusionMultiplicity k (L i) (L j) (L l) = N i j l :=
  h.2.2.2.2 i j l

/-- The unit object of a category realising fusion rules is simple. -/
theorem simple_unit (h : RealisesFusionRules k N L) : Simple (𝟙_ C) := by
  obtain ⟨e⟩ := h.unit_iso
  have := h.simple 0
  exact Simple.of_iso e.symm

section Schur

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

open scoped Classical in
/-- Over an algebraically closed field, in a category with kernels and finite-dimensional spaces
of morphisms, the space of morphisms between two labelled objects has dimension one when the
labels agree and zero otherwise. -/
theorem finrank_hom (h : RealisesFusionRules k N L) (i j : ι) :
    finrank k (L i ⟶ L j) = if i = j then 1 else 0 := by
  have := h.simple i
  have := h.simple j
  rw [finrank_hom_simple_simple k (L i) (L j)]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left ⟨Iso.refl _⟩, ite_eq_left rfl]
  · rw [ite_eq_right fun ⟨e⟩ => hij (h.eq_of_iso e), ite_eq_right hij]

end Schur

section Decomposition

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- Over an algebraically closed field, in a category with kernels and finite-dimensional spaces
of morphisms: if the product of two labelled objects is a direct sum of labelled objects, the
sum of the objects `L (c a)` over a finite index set, then the multiplicity `N i j l` is the
number of summands with the label `l`. -/
theorem card_eq_of_bicone (h : RealisesFusionRules k N L) (i j l : ι) {n : ℕ} (c : Fin n → ι)
    (b : Bicone fun a => L (c a)) (hb : b.IsBilimit) (e : L i ⊗ L j ≅ b.pt) :
    Nat.card {a // c a = l} = N i j l := by
  classical
  have : HasBiproduct fun a => L (c a) := HasBiproduct.mk ⟨b, hb⟩
  have := h.simple l
  have : ∀ a, Simple (L (c a)) := fun a => h.simple (c a)
  rw [← h.fusionCoeff_eq, fusionMultiplicity,
    Semisimple.finrank_hom_of_iso_biproduct (e ≪≫ biproduct.uniqueUpToIso _ hb) (L l),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card (Finset.filter_congr fun a _ => ?_)
  exact ⟨fun hca => ⟨eqToIso (by rw [hca])⟩, fun ⟨f⟩ => (h.eq_of_iso f).symm⟩

end Decomposition

section Semisimple

variable [IsAlgClosed k] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]

/-- In a semisimple locally finite category over an algebraically closed field (for instance
a fusion category) that realises the fusion rules `N`, the product of two labelled objects is a
direct sum of labelled objects in which the label `l` occurs `N i j l` times. -/
theorem exists_bicone (h : RealisesFusionRules k N L) (i j : ι) :
    ∃ (n : ℕ) (c : Fin n → ι) (b : Bicone fun a => L (c a)),
      Nonempty b.IsBilimit ∧ Nonempty (L i ⊗ L j ≅ b.pt) ∧
        ∀ l, Nat.card {a // c a = l} = N i j l := by
  have := AdmitsLocallyFinite.hasKernels k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := HasSimpleBiproducts.decompose (L i ⊗ L j)
  have hex : ∀ a, ∃ l, Nonempty (S a ≅ L l) := fun a => h.exists_iso (S a) (hX := hS a)
  choose c hc using hex
  let f : ∀ a, S a ≅ L (c a) := fun a => (hc a).some
  let b' : Bicone fun a => L (c a) :=
    { pt := b.pt
      π := fun a => b.π a ≫ (f a).hom
      ι := fun a => (f a).inv ≫ b.ι a
      ι_π := fun a a' => by
        rw [Category.assoc, ← Category.assoc (b.ι a), b.ι_π]
        by_cases haa : a = a'
        · subst haa
          simp
        · simp [haa] }
  have hb' : b'.IsBilimit := by
    refine isBilimitOfTotal b' ?_
    have : ∀ a, b'.π a ≫ b'.ι a = b.π a ≫ b.ι a := fun a => by
      change (b.π a ≫ (f a).hom) ≫ (f a).inv ≫ b.ι a = _
      simp
    rw [Finset.sum_congr rfl fun a _ => this a]
    exact IsBilimit.total hb
  exact ⟨n, c, b', ⟨hb'⟩, ⟨e⟩, fun l => h.card_eq_of_bicone i j l c b' hb' e⟩

end Semisimple

end RealisesFusionRules

end CatLib.TensorCategory
