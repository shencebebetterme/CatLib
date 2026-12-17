/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:43:54 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Pivotal.Basic
public import CatLib.FusionRing.PositiveBasis
public import CatLib.CategoryTheory.Monoidal.SumOfUnits

/-! # Tensor Serre subcategories and simple support

Membership of a semisimple object in a tensor subcategory can be tested
on its simple constituents. The same finite decompositions reduce tensor
and dual closure to tests on representatives, even in infinite rank.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory MonoidalPreadditive Limits
open scoped Classical
namespace CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

section Abelian
variable {C : Type*} [Category* C] [Abelian C] (S : Set (SimpleClass C))

/-- Supporting all simple subobjects on `S` is closed under extensions. -/
instance simpleSupport.extensions : (simpleSupport S).IsClosedUnderExtensions where
  prop_X₂_of_shortExact {t} ht hx hz i := by
    rintro ⟨f,hf⟩
    by_cases h : f ≫ t.g = 0
    · let := ht.mono_f
      obtain ⟨g,hg⟩ := ht.exact.lift' f h
      exact hx i ⟨g, fun e => hf (by rw [← hg, e, zero_comp])⟩
    · exact hz i ⟨_,h⟩

/-- If simples are projective, support on `S` is a Serre condition. -/
instance simpleSupport.serre [∀ i : SimpleClass C, Projective i.rep] :
    (simpleSupport S).IsSerreClass where

theorem simpleSupport.biproduct {n : ℕ} (V : Fin n → C)
    (h : ∀ i, simpleSupport S (V i)) : simpleSupport S (⨁ V) := by
  rintro i ⟨f,hf⟩
  by_contra hn
  apply hf
  apply CategoryTheory.Limits.biproduct.hom_ext
  intro j
  rw [zero_comp]
  exact not_ne_iff.mp fun hne => hn (h j i ⟨_,hne⟩)

end Abelian

section Tensor
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    {P : ObjectProperty C} (hp : IsTensorSubcategory P)
include hp

theorem IsTensorSubcategory.of_mono {X Y : C} (f : X ⟶ Y) [Mono f] (h : P Y) : P X :=
  hp.subquotient ⟨X, f, 𝟙 X, inferInstance, inferInstance⟩ h

theorem IsTensorSubcategory.of_iso {X Y : C} (e : X ≅ Y) (h : P X) : P Y :=
  hp.of_mono e.inv h

/-- A tensor subcategory contains a semisimple object if and only if
it contains all its simple constituents. -/
theorem IsTensorSubcategory.iff_support_of_semisimple {X : C} (hX : IsFiniteSemisimple X) :
    P X ↔ simpleSupport {i : SimpleClass C | P i.rep} X := by
  constructor
  · rintro h i ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    exact hp.of_mono f h
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := hX.exists_rep_decomposition
    exact hp.of_iso e.symm (hp.sum _ (simpleSupport.mem_of_decomposition _ h v e))

/-- In any semisimple category tensor subcategories are Serre subcategories. -/
theorem IsTensorSubcategory.serre_of_semisimple (ss : ∀ X : C, IsFiniteSemisimple X) :
    P.IsSerreClass := by
  let (i : SimpleClass C) := projective_of_semisimple ss i.rep
  have e : P = simpleSupport {i : SimpleClass C | P i.rep} :=
    funext fun X => propext (hp.iff_support_of_semisimple (ss X))
  rw [e]
  infer_instance

end Tensor

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]

section
variable [MonoidalPreadditive C] {S : Set (SimpleClass C)}

omit [RigidCategory C] in
/-- Test the support of a product on pairs of representatives from the two supports. -/
theorem simpleSupport.tensor_of_reps {T W : Set (SimpleClass C)} {X Y : C}
    (sx : IsFiniteSemisimple X) (sy : IsFiniteSemisimple Y)
    (hx : simpleSupport S X) (hy : simpleSupport T Y)
    (test : ∀ i ∈ S, ∀ j ∈ T, simpleSupport W (i.rep ⊗ j.rep)) :
    simpleSupport W (X ⊗ Y) := by
  obtain ⟨m, v, ⟨e⟩⟩ := sx.exists_rep_decomposition
  obtain ⟨n, w, ⟨d⟩⟩ := sy.exists_rep_decomposition
  apply (simpleSupport W).prop_of_mono (whiskerRightIso e Y ≪≫ rightDistributor _ Y).hom
  refine simpleSupport.biproduct _ _ fun i => ?_
  apply (simpleSupport W).prop_of_mono (whiskerLeftIso (v i).rep d ≪≫ leftDistributor _ _).hom
  exact simpleSupport.biproduct _ _ fun j => test _ (simpleSupport.mem_of_decomposition S hx v e i)
    _ (simpleSupport.mem_of_decomposition T hy w d j)

omit [RigidCategory C] [MonoidalPreadditive C] in
/-- The simple label of the unit supports precisely finite sums of the unit. -/
theorem simpleSupport.single_unit_iff {u : SimpleClass C} (eu : u.rep ≅ 𝟙_ C)
    {X : C} (sx : IsFiniteSemisimple X) :
    simpleSupport {u} X ↔ IsSumOfTensorUnits X := by
  constructor
  · intro h
    obtain ⟨n,v,⟨e⟩⟩ := sx.exists_rep_decomposition
    have hi (i : Fin n) : v i = u := simpleSupport.mem_of_decomposition _ h v e i
    exact ⟨n, ⟨e ≪≫ biproduct.mapIso (fun i => eqToIso (congrArg SimpleClass.rep (hi i)) ≪≫
      eu)⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    apply (simpleSupport {u}).prop_of_mono e.hom
    apply simpleSupport.biproduct
    intro i
    apply (simpleSupport {u}).prop_of_mono eu.inv
    exact (simpleSupport.rep_iff _ _).mpr rfl

end

/-- Compare the categorical and based adjoint constructions. This argument
applies to both the abstract Grothendieck ring and the regular matrix realization. -/
theorem adjointSubcategory_support_of_generators {A : Type*} [Ring A]
    (B : BasedRingData (SimpleClass C) A) (ss : ∀ X : C, IsFiniteSemisimple X)
    (coeff : ∀ i l : SimpleClass C, B.coeff i (B.dual i) l ≠ 0 ↔
      ∃ f : l.rep ⟶ i.rep ⊗ i.repᘁ, f ≠ 0)
    (generated : ∀ {Q : ObjectProperty C}, IsTensorSubcategory Q →
      ∀ {R : Set (SimpleClass C)}, (∀ i ∈ R, Q i.rep) → ∀ {i}, B.Generated R i → Q i.rep)
    (S : Set (SimpleClass C)) (closed : IsTensorSubcategory (simpleSupport (B.adjointSupport S))) :
    adjointSubcategory (simpleSupport S) = simpleSupport (B.adjointSupport S) := by
  funext X
  apply propext
  constructor
  · intro hx
    apply hx _ closed (closed.serre_of_semisimple ss)
    rintro Y ⟨V, hv, hV, ⟨e⟩⟩
    let i := SimpleClass.of V
    let d : i.rep ≅ V := SimpleClass.repOfIso V
    have hi : i ∈ S := hv i ⟨d.hom, (isIso_iff_nonzero _).mp inferInstance⟩
    apply closed.of_iso (e ≪≫ (d.symm ⊗ᵢ dualIso d)).symm
    intro l hl
    exact BasedRingData.Generated.of_mem ⟨i, hi, (coeff i l).mpr hl⟩
  · intro hx Q hq _ hgen
    apply (hq.iff_support_of_semisimple (ss X)).mpr
    intro l hl
    apply generated hq _ (hx l hl)
    rintro j ⟨i, hi, hn⟩
    obtain ⟨f, hf⟩ := (coeff i j).mp hn
    let := mono_of_nonzero_from_simple hf
    exact hq.of_mono f (hgen _ ⟨i.rep, (simpleSupport.rep_iff S i).mpr hi, inferInstance,
      ⟨Iso.refl _⟩⟩)

namespace BasedRingData
variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    {A : Type*} [Ring A] (B : BasedRingData (SimpleClass C) A)

/-- Agreement on the adjoint construction gives agreement at every step. -/
theorem tensorUpperCentral_support_of_adjoint
    (adj : ∀ S, adjointSubcategory (simpleSupport S) = simpleSupport (B.adjointSupport S))
    (n : ℕ) : tensorUpperCentral (C := C) n = simpleSupport (B.upperCentralSeries n) := by
  induction n with
  | zero =>
    funext X
    exact propext ⟨fun _ _ _ => Set.mem_univ _, fun _ => trivial⟩
  | succ n ih =>
    rw [tensorUpperCentral, ih, adj]
    rfl

/-- Triviality of a supported term can be checked on the simple labels. -/
theorem tensorUpperCentral_trivial_of_support
    (ss : ∀ X : C, IsFiniteSemisimple X) {u : SimpleClass C} (eu : u.rep ≅ 𝟙_ C)
    (hu : B.basis u = 1) (n : ℕ)
    (hs : tensorUpperCentral (C := C) n = simpleSupport (B.upperCentralSeries n)) :
    (∀ X : C, tensorUpperCentral n X ↔ IsSumOfTensorUnits X) ↔
      B.upperCentralSeries n = {i | B.basis i = 1} := by
  have e : {i | B.basis i = 1} = ({u} : Set (SimpleClass C)) := by
    ext i
    change B.basis i = 1 ↔ i = u
    rw [← hu, B.basis.injective.eq_iff]
  rw [e, hs]
  constructor
  · intro h
    ext i
    simpa only [simpleSupport.rep_iff] using
      (h i.rep).trans (simpleSupport.single_unit_iff eu (ss i.rep)).symm
  · intro h X
    rw [h]
    exact simpleSupport.single_unit_iff eu (ss X)

end BasedRingData

end CatLib
