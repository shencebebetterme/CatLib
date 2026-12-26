/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.SchurFamily
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.TensorCategory.FullSubcategory
public import CatLib.TensorCategory.FusionSystem
public import CatLib.TensorCategory.ThickMonoidal
public import CatLib.TensorCategory.Functor.Equivalence

@[expose] public section
open CatLib
/-! # Fusion subcategories of a fusion category are rigid -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace CatLib.TensorCategory

section Linear

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The endomorphisms of an object of a full subcategory of a linear category are the scalars
if and only if those of the underlying object are. -/
theorem bijective_algebraMap_end_fullSubcategory (P : ObjectProperty C)
    (X : P.FullSubcategory) :
    Function.Bijective (algebraMap k (End X)) ↔
      Function.Bijective (algebraMap k (End X.obj)) := by
  let e : End X ≃ₗ[k] End X.obj :=
    (End.linearEquiv (R := k)).trans
      ((InducedCategory.homLinearEquiv (R := k) (X := X) (Y := X)).trans
        (End.linearEquiv (R := k)).symm)
  have h : ⇑(algebraMap k (End X.obj)) = ⇑e ∘ ⇑(algebraMap k (End X)) := by

    funext c
    rw [Function.comp_apply, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      map_smul]
    rfl
  rw [h]
  exact (Function.Bijective.of_comp_iff' (LinearEquiv.bijective _) _).symm

variable (k) in
/-- **Schur's lemma** in a locally finite linear category over an algebraically closed field:
every endomorphism of a simple object is a scalar multiple of the identity. -/
theorem _root_.CatLib.AdmitsLocallyFinite.exists_eq_smul_id_of_simple [IsAlgClosed k] [AdmitsLocallyFinite k C]
    (X : C) (hX : Simple X) (f : X ⟶ X) : ∃ c : k, f = c • 𝟙 X := by
  let := AdmitsLocallyFinite.toAbelian k C
  have := AdmitsLocallyFinite.finite_hom (k := k) X X
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  exact ⟨c, hc.symm⟩

end Linear

section Retract

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [AdmitsLocallyFinite k C] [HasSimpleBiproducts C] (K : ObjectProperty C) [K.IsStableUnderRetracts]

include k in
/-- A simple object with scalar endomorphisms that has a non-zero morphism to an object of a
class closed under retracts lies in the class: it is a direct summand of that object. -/
theorem prop_out_of_finrank_ne_zero
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {Z : C} (hZ : K Z)
    (a : SimpleClass C) (h : finrank k (a.rep ⟶ Z) ≠ 0) : K a.rep := by
  let := AdmitsLocallyFinite.toAbelian k C
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  obtain ⟨s, r, hsr⟩ := D.exists_retract_of_finrank_ne_zero SimpleClass.homOrthogonal_out
    (fun a => hsplit a.rep inferInstance) SimpleClass.id_out_ne_zero h
  exact K.prop_of_retract ⟨s, r, hsr⟩ hZ

include k in
/-- An object that is not zero has a non-zero morphism from a simple object. -/
theorem exists_finrank_out_ne_zero {Z : C} (hZ : ¬ IsZero Z) :
    ∃ a : SimpleClass C, finrank k (a.rep ⟶ Z) ≠ 0 := by
  let := AdmitsLocallyFinite.toAbelian k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  by_contra hcon
  apply hZ
  rw [IsZero.iff_id_eq_zero, ← D.total]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h0 : D.ι j = 0 := by
    by_contra hne
    exact hcon ⟨D.idx j, (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.ι j, hne⟩).ne'⟩
  rw [h0, comp_zero]

end Retract

section Tensor

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C] (K : ObjectProperty C) [K.IsStableUnderRetracts]

/-- In a fusion category whose simple objects have scalar endomorphisms, let `K` be a class
of objects closed under tensor products and retracts. Then the classes of simple objects of
`K` are closed under passing to the dual class. -/
theorem prop_dual_out_of_tensor
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hK : ∀ X Y : C, K X → K Y → K (X ⊗ Y)) (a : SimpleClass C) (ha : K a.rep) :
    K (SimpleClass.dual k a).rep := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  have := SimpleClass.finite_of_admits k C
  let := Fintype.ofFinite (SimpleClass C)
  exact FusionClosure.dual_mem (D := {a : SimpleClass C | K a.rep})
    (SimpleClass.isFusionSystem_of_split k hsplit)
    (fun i j l hi hj hl => prop_out_of_finrank_ne_zero k K hsplit (hK _ _ hi hj) l hl) ha

end Tensor

namespace IsThickMonoidal

section Semisimple

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]
  (K : ObjectProperty C) [IsThickMonoidal K]

include k in
/-- An object of a semisimple category lies in a fusion subcategory as soon as every simple
object with a non-zero morphism to it does: it is a direct sum of such simple objects. -/
theorem prop_of_forall_out {Z : C}
    (h : ∀ a : SimpleClass C, finrank k (a.rep ⟶ Z) ≠ 0 → K a.rep) : K Z := by
  let := AdmitsLocallyFinite.toAbelian k C
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
  rw [← hpt]
  refine prop_of_bicone K b hb fun j => h _ ?_
  have hne : D.ι j ≠ 0 := by
    intro h0
    apply SimpleClass.id_out_ne_zero (D.idx j)
    rw [← D.ι_π j, h0, zero_comp]
  exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨D.ι j, hne⟩).ne'

end Semisimple

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C] (K : ObjectProperty C) [IsThickMonoidal K]

/-- **A fusion subcategory is closed under right duals.** In a fusion category whose simple
objects have scalar endomorphisms, a right dual `Y` of an object `X` of a fusion subcategory
lies in the subcategory. -/
theorem prop_rightDual_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {X Y : C}
    [ExactPairing X Y] (hX : K X) : K Y := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  refine prop_of_forall_out k K fun c hc => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso k c (c.rep)ᘁ
  have h1 : finrank k (c.rep ⊗ X ⟶ 𝟙_ C) = finrank k (c.rep ⟶ Y) :=
    (tensorRightHomLinearEquiv (k := k) c.rep X Y (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl c.rep) (λ_ Y)).finrank_eq
  have h2 : finrank k (𝟙_ C ⟶ c.rep ⊗ X) = finrank k (c.rep ⊗ X ⟶ 𝟙_ C) :=
    finrank_hom_symm_of_split k hsplit _ _
  have h3 : finrank k ((c.rep)ᘁ ⊗ 𝟙_ C ⟶ X) = finrank k (𝟙_ C ⟶ c.rep ⊗ X) :=
    (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) c.rep (c.rep)ᘁ X).finrank_eq
  have h4 : finrank k ((SimpleClass.dual k c).rep ⟶ X) = finrank k ((c.rep)ᘁ ⊗ 𝟙_ C ⟶ X) :=
    (Linear.homCongr k (e ≪≫ (ρ_ _).symm) (Iso.refl X)).finrank_eq
  have h5 : K (SimpleClass.dual k c).rep :=
    prop_out_of_finrank_ne_zero k K hsplit hX _ (by rw [h4, h3, h2, h1]; exact hc)
  have h6 := prop_dual_out_of_tensor k K hsplit (fun _ _ => K.prop_tensor) _ h5
  rwa [SimpleClass.dual_dual_of_split k hsplit] at h6

/-- **A fusion subcategory is closed under left duals.** In a fusion category whose simple
objects have scalar endomorphisms, a left dual `Y` of an object `X` of a fusion subcategory
lies in the subcategory. -/
theorem prop_leftDual_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) {X Y : C}
    [ExactPairing Y X] (hX : K X) : K Y := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  refine prop_of_forall_out k K fun c hc => ?_
  have h1 : finrank k (X ⊗ c.rep ⟶ 𝟙_ C) = finrank k (c.rep ⟶ Y) :=
    (tensorLeftHomLinearEquiv (k := k) c.rep Y X (𝟙_ C)).finrank_eq.trans
      (Linear.homCongr k (Iso.refl c.rep) (ρ_ Y)).finrank_eq
  have h2 : finrank k (𝟙_ C ⟶ X ⊗ c.rep) = finrank k (X ⊗ c.rep ⟶ 𝟙_ C) :=
    finrank_hom_symm_of_split k hsplit _ _
  have h3 : finrank k (Xᘁ ⊗ 𝟙_ C ⟶ c.rep) = finrank k (𝟙_ C ⟶ X ⊗ c.rep) :=
    (tensorLeftHomLinearEquiv (k := k) (𝟙_ C) X Xᘁ c.rep).finrank_eq
  have h4 : finrank k (c.rep ⟶ Xᘁ) = finrank k (Xᘁ ⊗ 𝟙_ C ⟶ c.rep) :=
    (finrank_hom_symm_of_split k hsplit _ _).trans
      (Linear.homCongr k (ρ_ (Xᘁ : C)).symm (Iso.refl c.rep)).finrank_eq
  exact prop_out_of_finrank_ne_zero k K hsplit
    (prop_rightDual_of_split k K hsplit (X := X) (Y := Xᘁ) hX) c
    (by rw [h4, h3, h2, h1]; exact hc)

/-- **A fusion subcategory of a fusion category is a fusion category.** In a fusion category
`C` whose simple objects have scalar endomorphisms, the full subcategory on a fusion
subcategory `K`, with the linear and monoidal structures of `C`, is a fusion category. -/
theorem isFusion_fullSubcategory_of_split
    (hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) :
    AdmitsFusion k K.FullSubcategory := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  classical
  let := AdmitsLocallyFinite.toAbelian k C
  let := AdmitsMultitensor.rigidCategory k C
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have := fun X Y : C => AdmitsLocallyFinite.finite_hom (k := k) X Y
  have : HasFiniteBiproducts K.FullSubcategory := HasFiniteBiproducts.of_hasFiniteProducts
  have := SimpleClass.finite_of_admits k C
  let S : {a : SimpleClass C // K a.rep} → K.FullSubcategory := fun i => ⟨i.1.rep, i.2⟩
  refine SemisimpleAbelian.isFusion_of_family k S ?_ ?_ ?_ ?_ inferInstance inferInstance ?_
  · intro i j f
    by_cases hf : f.hom = 0
    · exact Or.inl (ObjectProperty.hom_ext _ hf)
    · have : IsIso f.hom := isIso_of_hom_simple hf
      exact Or.inr ((K.isIso_hom_iff f).mp this)
  · intro i j
    exact Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := S i) (Y := S j)).symm
  · intro X
    obtain ⟨D⟩ := nonempty_decomposition_out k X.obj
    let c : Fin D.n → {a : SimpleClass C // K a.rep} := fun j =>
      ⟨D.idx j, K.prop_of_retract ⟨D.ι j, D.π j, D.ι_π j⟩ X.property⟩
    let ι : ∀ j, S (c j) ⟶ X := fun j => K.homMk (D.ι j)
    let π : ∀ j, X ⟶ S (c j) := fun j => K.homMk (D.π j)
    refine ⟨D.n, c, { pt := X, π := π, ι := ι, ι_π := fun j j' => ?_ },
      ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
    · by_cases h : j = j'
      · subst h
        rw [dite_eq_left rfl]
        exact ObjectProperty.hom_ext _ (D.ι_π j)
      · rw [dite_eq_right h]
        exact ObjectProperty.hom_ext _ (D.ι_π_ne j j' h)
    · apply ObjectProperty.hom_ext
      exact (map_sum (InducedCategory.homAddEquiv (X := X) (Y := X))
        (fun j => π j ≫ ι j) Finset.univ).trans D.total
  · exact ⟨{ rightDual := fun X =>
              { rightDual := ⟨(X.obj)ᘁ, prop_rightDual_of_split k K hsplit X.property⟩
                exact := K.exactPairingFullSubcategory X ⟨_, _⟩ }
             leftDual := fun X =>
              { leftDual := ⟨ᘁ(X.obj), prop_leftDual_of_split k K hsplit X.property⟩
                exact := K.exactPairingFullSubcategory ⟨_, _⟩ X } }⟩
  · exact (bijective_algebraMap_end_fullSubcategory K (𝟙_ K.FullSubcategory)).mpr
      (AdmitsTensor.unit_scalars (k := k) (C := C))

end Fusion

section AlgClosed

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [AdmitsFusion k C] (K : ObjectProperty C)
  [IsThickMonoidal K]

include k in
/-- A fusion subcategory of a fusion category over an algebraically closed field contains
every right dual of each of its objects. -/
theorem prop_rightDual {X Y : C} [ExactPairing X Y] (hX : K X) : K Y :=
  prop_rightDual_of_split k K (AdmitsLocallyFinite.exists_eq_smul_id_of_simple k) hX

/-- A fusion subcategory of a fusion category over an algebraically closed field is a fusion
category: the full subcategory on it, with the linear and monoidal structures of the ambient
category, is one. -/
theorem isFusion_fullSubcategory : AdmitsFusion k K.FullSubcategory :=
  isFusion_fullSubcategory_of_split k K (AdmitsLocallyFinite.exists_eq_smul_id_of_simple k)

end AlgClosed

end IsThickMonoidal

end CatLib.TensorCategory
