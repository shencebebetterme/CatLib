/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Müger's modularity criterion for a pre-modular category with split simple objects.
-/
public import CatLib.TensorCategory.Pivotal.HaarDecomposition
public import CatLib.TensorCategory.Pivotal.ModularityCriterion
public import CatLib.TensorCategory.MugerCenterSimple
public import CatLib.TensorCategory.RibbonDual
public import CatLib.TensorCategory.SplitSimple
public import CatLib.TensorCategory.TwistScalar

@[expose] public section
open CatLib
/-!
# The modularity criterion

Let `C` be a pre-modular category over a field `k` (`CatLib.TensorCategory.IsPremodular k θ`: a fusion
category with a braiding and a ribbon structure `θ`) whose simple objects have only scalar
endomorphisms; the field is arbitrary.  Then

`CatLib.TensorCategory.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter`:
`C` is modular if and only if `∑ d(X)² ≠ 0` and the Müger centre of `C` is trivial

(Müger, *From subfactors to categories and topology II*, Corollary 7.11; *On the structure of
modular categories*, Corollary 2.16; Etingof–Gelaki–Nikshych–Ostrik, Proposition 8.20.12).

The proof applies the criterion for a family of objects with a cyclic trace,
`Pivotal.isUnit_det_trace_monodromy_iff`, to the chosen representatives of the classes of simple
objects, their right duals with the pairings twisted by `θ`, and the scalar-valued trace of `θ`.
Its categorical inputs are the sliding lemma
(`Pivotal.sum_encircle_whiskerRight_comp_monodromy_of_decomposition`) and the equality of the
left and right dimensions in a ribbon category (`CatLib.TensorCategory.leftTrace_twistedPairing_id` and
`CatLib.TensorCategory.ribbonDim_rightDual`).
-/

open CategoryTheory MonoidalCategory BraidedCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

section Spherical

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- For a twist `θ`, the left trace of the identity of `X`, for the two-sided dual `Xᘁ` with the
pairing twisted by `θ`, is the dimension of the dual of `X`. -/
theorem leftTrace_twistedPairing_id (hθ : IsTwist θ) (X : C) :
    @Pivotal.leftTrace C _ _ X Xᘁ _ (twistedPairing θ X) (𝟙 X) = ribbonDim θ (Xᘁ : C) := by
  let _ := twistedPairing θ X
  have hnat : θ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    have h := θ.hom.naturality (ε_ X (Xᘁ : C))
    simp only [Functor.id_obj, Functor.id_map] at h
    rw [← h, hθ.app_unit, Category.comp_id]
  have key : θ.hom.app (Xᘁ : C) ▷ X ≫ (β_ (Xᘁ : C) X).hom ≫ θ.hom.app X ▷ (Xᘁ : C) ≫
      (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ : C) = ε_ X (Xᘁ : C) := by
    calc
      _ = ((β_ (Xᘁ : C) X).hom ≫ (β_ X (Xᘁ : C)).hom ≫
            (θ.hom.app (Xᘁ : C) ⊗ₘ θ.hom.app X)) ≫ ε_ X (Xᘁ : C) := by
        simp [MonoidalCategory.tensorHom_def]
      _ = _ := by rw [← hθ.app_tensor (Xᘁ : C) X, hnat]
  dsimp only [ribbonDim]
  rw [ribbonTrace_eq_of_exactPairing θ (Xᘁ : C) X (𝟙 (Xᘁ : C))]
  dsimp only [Pivotal.leftTrace]
  rw [twistedPairing, Pivotal.twistedSwap_evaluation]
  dsimp only [Pivotal.swapEvaluation]
  simp only [Category.id_comp, MonoidalCategory.whiskerLeft_id, Iso.app_hom]
  rw [key]

end Spherical

section Criterion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **Müger's modularity criterion.**  Let `C` be a pre-modular category over a field `k` whose
simple objects have only scalar endomorphisms.  Then `C` is modular if and only if its dimension
`∑ d(X)²` is nonzero and its Müger centre is trivial. -/
theorem isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter (θ : 𝟭 C ≅ 𝟭 C)
    (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    IsModular k θ ↔ premodularDim k θ ≠ 0 ∧ HasTrivialMugerCenter C := by
  classical
  obtain ⟨hF, hθ⟩ := hC
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  have hunitEnd : Function.Bijective (algebraMap k (End (𝟙_ C))) := AdmitsTensor.unit_scalars
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
  have := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let X : SimpleClass C → C := fun a => a.rep
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.rep
  let tr : ∀ A : C, (A ⟶ A) →ₗ[k] k := fun A =>
    { toFun := fun f => endScalar k (ribbonTrace θ f)
      map_add' := fun f g => by rw [ribbonTrace_add, endScalar_add hunitEnd]
      map_smul' := fun c f => by
        rw [ribbonTrace_smul, endScalar_smul]
        rfl }
  have htr : ∀ (A : C) (f : A ⟶ A), tr A f = endScalar k (ribbonTrace θ f) := fun A f => rfl
  have hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), tr A (f ≫ g) = tr B (g ≫ f) := by
    intro A B f g
    rw [htr, htr, ribbonTrace_comm]
  have hptr : ∀ (i : SimpleClass C) (V : C) (h : V ⊗ X i ⟶ V ⊗ X i),
      tr (V ⊗ X i) h = tr V (Pivotal.rightPartialTrace (X i) (X' i) h) := by
    intro i V h
    rw [htr, htr, ribbonTrace_eq_ribbonTrace_rightPartialTrace hθ.1]
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero (𝟙_ C)
  have hunit : ∀ g : 𝟙_ C ⟶ 𝟙_ C, g = tr (𝟙_ C) g • 𝟙 (𝟙_ C) := by
    intro g
    obtain ⟨c, rfl⟩ := exists_smul_id_eq hunitEnd g
    rw [htr, ribbonTrace_smul]
    have hd : ribbonTrace θ (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := ribbonDim_unit θ hθ.1.app_unit
    rw [hd, endScalar_smul_id k h1]
  let one : SimpleClass C := SimpleClass.of (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.rep_iso (𝟙_ C)
  obtain ⟨dual, hdual⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hsph : ∀ i, Pivotal.leftTrace (X i) (X' i) (𝟙 (X i)) = tr (X i) (𝟙 (X i)) • 𝟙 (𝟙_ C) := by
    intro i
    rw [htr]
    have h2 : Pivotal.leftTrace (X i) (X' i) (𝟙 (X i)) = ribbonDim θ (X i) := by
      rw [← ribbonDim_rightDual hθ (X i)]
      exact leftTrace_twistedPairing_id hθ.1 (X i)
    rw [h2]
    exact (endScalar_smul_id_eq hunitEnd _).symm
  have hhaar : ∀ (w : SimpleClass C) (U : C),
      (∑ i, tr (X i) (𝟙 (X i)) • Pivotal.encircle (X i) (X' i) (X w)) ▷ U ≫
          (CatLib.doubleBraiding (X w) U).hom =
        (∑ i, tr (X i) (𝟙 (X i)) • Pivotal.encircle (X i) (X' i) (X w)) ▷ U := fun w U =>
    Pivotal.sum_encircle_whiskerRight_comp_monodromy_of_decomposition X X'
      (fun i => tr (X i) (𝟙 (X i))) hsph SimpleClass.homOrthogonal_out
      (fun a => hsplit' a.rep inferInstance) SimpleClass.id_out_ne_zero ⟨one, ⟨e1⟩⟩
      (fun i => nonempty_decomposition_out k _) (fun i => nonempty_decomposition_out k _) U
      (fun i => nonempty_decomposition_out k _) (fun i => nonempty_decomposition_out k _) (X w)
  have key := Pivotal.isUnit_det_trace_monodromy_iff X X' tr hcyc hptr hunit
    SimpleClass.homOrthogonal_out (fun a => hsplit' a.rep inferInstance)
    SimpleClass.id_out_ne_zero (fun y z => nonempty_decomposition_out k _) one e1 dual
    (fun a => ⟨(hdual a).some.symm⟩) hhaar
  have hS : sMatrix k θ = Matrix.of fun i j => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom :=
    rfl
  have hmod : IsModular k θ ↔ IsUnit (sMatrix k θ).det := by
    rw [isUnit_iff_ne_zero, ← Matrix.nondegenerate_iff_det_ne_zero]
    exact ⟨fun h => h.2.2, fun h => ⟨⟨hF, hθ⟩, hfin, h⟩⟩
  have hdim : premodularDim k θ = ∑ i, tr (X i) (𝟙 (X i)) ^ 2 :=
    (ite_eq_left ⟨hF, hθ⟩).trans (finsum_eq_sum_of_fintype _)
  have hZ : HasTrivialMugerCenter C ↔
      ∀ w, (∀ U : C, (CatLib.doubleBraiding (X w) U).hom = 𝟙 (X w ⊗ U)) → w = one := by
    rw [hasTrivialMugerCenter_iff_forall_simple k]
    constructor
    · intro h w hw
      obtain ⟨e⟩ := h (X w) inferInstance fun U _ => hw U
      exact SimpleClass.eq_of_nonempty_rep_iso ⟨e ≪≫ e1.symm⟩
    · intro h Y hY hT
      obtain ⟨e⟩ := SimpleClass.rep_iso Y
      have hw : SimpleClass.of Y = one :=
        h (SimpleClass.of Y) fun U => (centralizer_of_iso e.symm hT) U trivial
      exact ⟨e.symm ≪≫ eqToIso (congrArg SimpleClass.rep hw) ≪≫ e1⟩
  rw [hmod, hS, key, hdim, hZ]

end Criterion

end CatLib.TensorCategory
