/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.CentralizerModular.
-/
module
/-
The centralizer of a fusion subcategory of a modular category.
-/
public import CatLib.TensorCategory.Pivotal.DoubleCentralizer.Properties
public import CatLib.CategoryTheory.Semisimple.SchurFamily.Properties
public import CatLib.TensorCategory.CentralizerModular
public import CatLib.TensorCategory.PremodularFamily
public import CatLib.TensorCategory.SubcategoryModular.Properties
public import CatLib.TensorCategory.ModularSubcategory

@[expose] public section
open CatLib
/-! # Centralizers in a modular category -/

open CategoryTheory MonoidalCategory BraidedCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

section Modular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- A class of objects is a modular subcategory if and only if it is a thick monoidal class
that contains the duals of its objects and whose full subcategory is a modular category: the
closure conditions in the definition of a modular subcategory are the fields of
`CatLib.TensorCategory.IsThickMonoidal`. -/
theorem isModularSubcategory_iff_isThickMonoidal (θ : 𝟭 C ≅ 𝟭 C) (P : ObjectProperty C) :
    IsModularSubcategory k θ P ↔ ∃ (_ : IsThickMonoidal P) (h : ∀ X : C, P X → P Xᘁ),
      letI := P.rightRigidFullSubcategory h
      IsModular k (restrictTwist P θ) := by
  constructor
  · rintro ⟨hmon, hret, hsum, h, hm⟩
    exact ⟨{ toIsMonoidal := hmon, toIsStableUnderRetracts := hret, prop_biprod := hsum }, h, hm⟩
  · rintro ⟨hP, h, hm⟩
    exact ⟨hP.toIsMonoidal, hP.toIsStableUnderRetracts, hP.prop_biprod, h, hm⟩

/-- A fusion subcategory of a pre-modular category that contains the dual of each of its
objects is a modular subcategory if and only if the block of the S-matrix of the ambient
category on the classes of its simple objects is invertible. -/
theorem isModularSubcategory_iff_isUnit_det [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)
    (P : ObjectProperty C) [IsThickMonoidal P] (h : ∀ X : C, P X → P Xᘁ)
    (hC : IsPremodular k θ) (K : Finset (SimpleClass C)) (hK : ∀ a, a ∈ K ↔ P a.rep) :
    IsModularSubcategory k θ P ↔ IsUnit (Matrix.of fun a b : K => sMatrix k θ a b).det := by
  rw [← isModular_restrictTwist_iff_isUnit_det k θ P h hC K hK,
    isModularSubcategory_iff_isThickMonoidal]
  exact ⟨fun ⟨_, _, hm⟩ => hm, fun hm => ⟨inferInstance, h, hm⟩⟩

/-- The three facts on the centralizer of a fusion subcategory `D`, closed under duals, of a
pre-modular category with split simple objects, on the classes of simple objects: a modular
`D` meets its centralizer in the class of the unit object only, and if the category is modular
then the centralizer of the centralizer of `D` is `D`, and the centralizer of a modular `D` is
modular. -/
private theorem centralizer_aux (θ : 𝟭 C ≅ 𝟭 C) (hpre : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ) :
    (IsModularSubcategory k θ D →
        ∀ a : SimpleClass C, D a.rep → braidedCentralizer D a.rep → Nonempty (a.rep ≅ 𝟙_ C)) ∧
      (IsModular k θ → ∀ a : SimpleClass C, braidedCentralizer (braidedCentralizer D) a.rep → D a.rep) ∧
      (IsModular k θ → IsModularSubcategory k θ D →
        IsModularSubcategory k θ (braidedCentralizer D)) := by
  classical
  have hF := hpre.1
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let X : SimpleClass C → C := fun a => a.rep
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.rep
  obtain ⟨tr, htr, hcyc, hptr', hunit, hleft'⟩ := exists_cyclicTrace_of_isPremodular k θ hpre
  have hptr : ∀ (i : SimpleClass C) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (Pivotal.rightPartialTrace (X i) (X' i) h) := fun i => hptr' (X i)
  have hleft : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C) :=
    fun i => hleft' (X i)
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hdual : ∀ i, Nonempty (X' i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  let one : SimpleClass C := SimpleClass.of (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.rep_iso (𝟙_ C)
  have hS : ∀ i j : SimpleClass C,
      tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom = sMatrix k θ i j := fun i j => htr _ _
  have hSK : ∀ K : Finset (SimpleClass C),
      (Matrix.of fun i j : K => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom) =
        Matrix.of fun a b : K => sMatrix k θ a b := fun K => by
    ext i j
    exact hS i j
  have hdet : IsModular k θ → IsUnit (Matrix.of fun i j =>
      tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det := by
    rintro ⟨-, _, hnd⟩
    have h : (Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom) =
        sMatrix k θ := by
      ext i j
      exact hS i j
    rw [h, isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero]
    exact hnd
  let K : Finset (SimpleClass C) := Finset.univ.filter fun a => D a.rep
  let K' : Finset (SimpleClass C) := Finset.univ.filter fun a => braidedCentralizer D a.rep
  let K'' : Finset (SimpleClass C) :=
    Finset.univ.filter fun a => braidedCentralizer (braidedCentralizer D) a.rep
  have hK : ∀ a, a ∈ K ↔ D a.rep := fun a => by simp [K]
  have hK'0 : ∀ a, a ∈ K' ↔ braidedCentralizer D a.rep := fun a => by simp [K']
  have hK''0 : ∀ a, a ∈ K'' ↔ braidedCentralizer (braidedCentralizer D) a.rep := fun a => by simp [K'']
  have hone : one ∈ K := (hK one).mpr (IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit)
  have hKdual : ∀ i ∈ K, dual i ∈ K := fun i hi =>
    (hK _).mpr (IsThickMonoidal.prop_of_iso D (hdual i).some (hD _ ((hK i).mp hi)))
  have hKdec : ∀ y ∈ K, ∀ z ∈ K, ∃ Dec : Decomposition X (X y ⊗ X z), ∀ j, Dec.idx j ∈ K := by
    intro y hy z hz
    obtain ⟨Dec⟩ := nonempty_decomposition_out k (y.rep ⊗ z.rep)
    exact ⟨Dec, fun j => (hK _).mpr (D.prop_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩
      (D.prop_tensor ((hK y).mp hy) ((hK z).mp hz)))⟩
  have hK' : ∀ w, w ∈ K' ↔ ∀ i ∈ K, (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := by
    intro w
    rw [hK'0, centralizer_iff_forall_simpleClass k]
    exact ⟨fun h i hi => h i ((hK i).mp hi), fun h i hi => h i ((hK i).mpr hi)⟩
  have hK'' : ∀ w, w ∈ K'' ↔ ∀ i ∈ K', (CatLib.doubleBraiding (X w) (X i)).hom = 𝟙 (X w ⊗ X i) := by
    intro w
    rw [hK''0, centralizer_iff_forall_simpleClass k]
    exact ⟨fun h i hi => h i ((hK'0 i).mp hi), fun h i hi => h i ((hK'0 i).mpr hi)⟩
  have hdec : ∀ y z, Nonempty (Decomposition X (X y ⊗ X z)) := fun y z =>
    nonempty_decomposition_out k _
  have hKdet : IsModularSubcategory k θ D → IsUnit (Matrix.of fun i j : K =>
      tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det := fun hm => by
    rw [hSK]
    exact (isModularSubcategory_iff_isUnit_det k θ D hD hpre K hK).mp hm
  refine ⟨fun hm a ha ha' => ?_, fun hC a ha => ?_, fun hC hm => ?_⟩
  · have h := ((Pivotal.isUnit_det_trace_monodromy_finset_iff X X' tr hcyc hptr hunit hleft
      SimpleClass.homOrthogonal_out (fun a => hsplit' a.rep inferInstance)
      SimpleClass.id_out_ne_zero one e1 dual hdual K hone hKdual hKdec).mp (hKdet hm)).2 a
      ((hK a).mpr ha) ((hK' a).mp ((hK'0 a).mpr ha'))
    rw [h]
    exact ⟨e1⟩
  · have h := (Pivotal.centralizer_centralizer_eq X X' tr hcyc hptr hunit hleft
      SimpleClass.homOrthogonal_out (fun a => hsplit' a.rep inferInstance)
      SimpleClass.id_out_ne_zero hdec one e1 dual hdual (hdet hC) K K' K'' hone hKdual hKdec hK'
      hK'').1
    exact (hK a).mp (h ▸ (hK''0 a).mpr ha)
  · have h := Pivotal.isUnit_det_trace_monodromy_centralizer X X' tr hcyc hptr hunit hleft
      SimpleClass.homOrthogonal_out (fun a => hsplit' a.rep inferInstance)
      SimpleClass.id_out_ne_zero hdec one e1 dual hdual (hdet hC) K K' hone hKdual hKdec hK'
      (hKdet hm)
    rw [hSK] at h
    exact (isModularSubcategory_iff_isUnit_det k θ (braidedCentralizer D)
      (fun X hX => centralizer_of_exactPairing hX) hpre K' hK'0).mpr h

/-- **The double centralizer theorem** (Müger, *On the structure of modular categories*,
Theorem 3.2 (i)).  In a modular category with split simple objects, the centralizer of the
centralizer of a fusion subcategory closed under duals is the subcategory itself. -/
theorem centralizer_centralizer_eq_of_isModular (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ) :
    braidedCentralizer (braidedCentralizer D) = D := by
  refine le_antisymm (fun Y hY => ?_) (le_doubleCentralizer D)
  have hF := hC.1.1
  have := AdmitsLocallyFinite.hasFiniteBiproducts k C
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  obtain ⟨Dec⟩ := nonempty_decomposition_out k Y
  exact IsThickMonoidal.prop_of_decomposition D Dec fun j =>
    (centralizer_aux k θ hC.1 hsplit D hD).2.1 hC (Dec.idx j)
      (centralizer_of_retract ⟨Dec.ι j, Dec.π j, Dec.ι_π j⟩ hY)

/-- **The centralizer of a modular subcategory of a modular category is a modular
subcategory** (Müger, *On the structure of modular categories*, Corollary 3.5), for a modular
category with split simple objects. -/
theorem IsModularSubcategory.centralizer (θ : 𝟭 C ≅ 𝟭 C) (hC : IsModular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (D : ObjectProperty C) (hm : IsModularSubcategory k θ D) :
    IsModularSubcategory k θ (braidedCentralizer D) := by
  obtain ⟨_, hD, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ D).1 hm
  exact (centralizer_aux k θ hC.1 hsplit D hD).2.2 hC hm

end Modular

end CatLib.TensorCategory
