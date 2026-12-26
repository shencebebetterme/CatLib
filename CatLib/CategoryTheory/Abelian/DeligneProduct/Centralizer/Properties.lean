/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DeligneProduct.Centralizer.
-/
module
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Centralizer
public import CatLib.CategoryTheory.Abelian.DeligneProduct.Generation.Properties
public import CatLib.TensorCategory.FusionSubcategory.Properties
public import CatLib.TensorCategory.PremodularFamily

@[expose] public section
open CatLib
/-! # A non-degenerate subcategory of a braided fusion category splits off -/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

universe w v u

namespace CatLib.TensorCategory

section premodular

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **A pre-modular category is the product of a modular subcategory and its centralizer.**
Let `C` be a pre-modular category over `k` whose simple objects have only scalar endomorphisms
and `K` a fusion subcategory, with `Kf` the finite set of the classes of its simple objects.
If the block of the S-matrix of `C` on `Kf` is invertible, then the functor `(X, Y) ↦ X ⊗ Y`
on the product of `K` and its centralizer exhibits `C` as their Deligne product. -/
theorem isDeligneProduct_tensor_centralizer [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C) (hC : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    (K : ObjectProperty C) [IsThickMonoidal K] (Kf : Finset (SimpleClass C))
    (hKf : ∀ a, a ∈ Kf ↔ K a.rep)
    (hKdet : IsUnit (Matrix.of fun a b : Kf => sMatrix k θ a b).det) :
    IsDeligneProduct k ((K.ι.prod (braidedCentralizer K).ι) ⋙ tensor C) := by
  have hF : AdmitsFusion k C := hC.1
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have hsimple1 : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  have hsplit' : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X hX =>
    exists_eq_smul_id_of_surjective_algebraMap (hsplit X hX).2
  have hMP := AdmitsMultitensor.monoidalPreadditive (k := k) (C := C)
  have hML := AdmitsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨tr, htr, hcyc, hptr, hunit, hleft⟩ := exists_cyclicTrace_of_isPremodular k θ hC
  let X : SimpleClass C → C := fun a => a.rep
  let X' : SimpleClass C → C := fun a => (a.rep)ᘁ
  let _ : ∀ a, ExactPairing (X' a) (X a) := fun a => twistedPairing θ a.rep
  let one : SimpleClass C := SimpleClass.of (𝟙_ C)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ C) := SimpleClass.rep_iso (𝟙_ C)
  obtain ⟨dual, hdual⟩ := SimpleClass.exists_dual_of_split k hsplit' X'
  have hdual' : ∀ i, Nonempty (X' i ≅ X (dual i)) := fun i => ⟨(hdual i).some.symm⟩
  obtain ⟨hone, hKdual, hKdec, hcent⟩ := IsThickMonoidal.finset_simpleClass k hsplit' K Kf
    hKf X' one e1 dual hdual'
  have o : HomOrthogonal X := by
    obtain ⟨a, rfl⟩ := AdmitsLocallyFinite.abelian (k := k) (C := C)
    exact SimpleClass.homOrthogonal_out
  have hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i) := fun i =>
    hsplit' i.rep inferInstance
  have hX : ∀ i, 𝟙 (X i) ≠ 0 := SimpleClass.id_out_ne_zero
  have hKdet' : IsUnit (Matrix.of fun i j : Kf =>
      tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom).det := by
    have hM : (Matrix.of fun i j : Kf => tr (X i ⊗ X j) (CatLib.doubleBraiding (X i) (X j)).hom) =
        Matrix.of fun a b : Kf => sMatrix k θ a b := by
      ext i j
      simp only [Matrix.of_apply]
      rw [htr]
      rfl
    rw [hM]
    exact hKdet
  have hZ := ((Pivotal.isUnit_det_trace_monodromy_finset_iff X X' tr hcyc (fun i => hptr (X i))
    hunit (fun i => hleft (X i)) o hs hX one e1 dual hdual' Kf hone hKdual hKdec).mp hKdet').2
  refine isDeligneProduct_tensor_centralizer_of_forall k hsplit' K (fun w hw hw' => ?_)
    fun z => ?_
  · rw [hZ w ((hKf w).mpr hw) fun u hu => hw' _ ((hKf u).mp hu)]
    exact ⟨e1⟩
  · obtain ⟨y, hy, w, hw, he⟩ := Pivotal.exists_iso_tensor_of_isUnit_det X X' tr hcyc
      (fun i => hptr (X i)) hunit (fun i => hleft (X i)) o hs hX
      (fun y z => nonempty_decomposition_out k _) one e1 dual hdual' Kf hone hKdual hKdec hKdet' z
    exact ⟨X y, X w, (hKf y).mp hy, hcent _ hw, he⟩

end premodular

end CatLib.TensorCategory
