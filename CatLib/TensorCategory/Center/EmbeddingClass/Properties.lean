/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.DrinfeldCenter.EmbeddingClass.
-/
module
public import CatLib.TensorCategory.SplittingFamily.Laws
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.TensorCategory.SimpleClassFunctor
/-
The classes of simple objects under a fully faithful functor, and a braided fusion category
inside its Drinfeld centre.
-/
public import CatLib.TensorCategory.Center.Factorization.Properties
public import CatLib.TensorCategory.SplittingFamily.Properties

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
open CatLib
/-! # A braided fusion category inside its Drinfeld centre, on classes of simple objects -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v v₁ v₂ u u₁ u₂

namespace CategoryTheory.Semisimple.Decomposition

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {D : Type u₂} [Category.{v₂} D]
  [Preadditive D] {I : Type*} {X : I → C} {Z : C}

/-- The image of a direct sum decomposition under an additive functor. -/
def functorMap (Dec : Decomposition X Z) (F : C ⥤ D) [F.Additive] :
    Decomposition (fun i => F.obj (X i)) (F.obj Z) where
  n := Dec.n
  idx := Dec.idx
  ι j := F.map (Dec.ι j)
  π j := F.map (Dec.π j)
  ι_π j := by rw [← F.map_comp, Dec.ι_π, F.map_id]
  ι_π_ne j j' h := by rw [← F.map_comp, Dec.ι_π_ne j j' h, F.map_zero]
  total := by
    simp_rw [← F.map_comp]
    rw [← F.map_sum, Dec.total, F.map_id]

end CategoryTheory.Semisimple.Decomposition

namespace CatLib.TensorCategory

section FullyFaithful

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [AdmitsLocallyFinite k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [AdmitsLocallyFinite k D]
  [HasSimpleBiproducts D]
  (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- The multiplicity of the chosen representative of a class `w` of simple objects of the target
in the image of an object `Y` is the sum of the multiplicities in `Y` of the classes with
image `w`. -/
theorem _root_.CatLib.SimpleClass.finrank_out_hom_map_obj [HasSimpleBiproducts C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass D)] (w : SimpleClass D) (Y : C) :
    finrank k (w.rep ⟶ F.obj Y) =
      ∑ c : SimpleClass C, finrank k (c.rep ⟶ Y) *
        (if SimpleClass.map F (fun X _ => simple_map_of_full k F X) c = w then 1 else 0) := by
  classical
  let := AdmitsLocallyFinite.toAbelian k C
  let := AdmitsLocallyFinite.toAbelian k D
  obtain ⟨Dec⟩ := nonempty_decomposition_out k Y
  have hsC : ∀ (a : SimpleClass C) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep :=
    fun a f => AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  have hsD : ∀ (a : SimpleClass D) (f : a.rep ⟶ a.rep), ∃ c : k, f = c • 𝟙 a.rep :=
    fun a f => AdmitsLocallyFinite.exists_eq_smul_id_of_simple k a.rep inferInstance f
  let Dec' : Decomposition (fun a : SimpleClass D => a.rep) (F.obj Y) :=
    (Dec.functorMap F).mapIso (SimpleClass.map F (fun X _ => simple_map_of_full k F X)) fun c =>
      (SimpleClass.repMapIso F (fun X _ => simple_map_of_full k F X) c).symm
  rw [Dec'.finrank_hom SimpleClass.homOrthogonal_out hsD SimpleClass.id_out_ne_zero w,
    Fintype.card_subtype, Finset.card_filter]
  have h := Dec.sum_idx (k := k) SimpleClass.homOrthogonal_out hsC SimpleClass.id_out_ne_zero
    (fun c => if SimpleClass.map F (fun X _ => simple_map_of_full k F X) c = w then 1 else 0)
  simp only [smul_eq_mul] at h
  exact h

end FullyFaithful

section Monoidal

variable (k : Type w) [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]

/-- **Fusion multiplicities under a fully faithful functor.** For a fully faithful linear
monoidal functor `F`, the class `w` of simple objects of the target occurs in the product of the
images of the classes `a` and `b` with multiplicity the sum of the `N_{a b}^c` over the classes
`c` with image `w`. -/
theorem _root_.CatLib.SimpleClass.fusionCoeff_out_mapOfFull [AdmitsLocallyFinite k C] [HasSimpleBiproducts C]
    [AdmitsLocallyFinite k D] [HasSimpleBiproducts D] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass D)] (a b : SimpleClass C) (w : SimpleClass D) :
    fusionMultiplicity k (SimpleClass.map F (fun X _ => simple_map_of_full k F X) a).rep (SimpleClass.map F (fun X _ => simple_map_of_full k F X) b).rep w.rep =
      ∑ c : SimpleClass C, fusionMultiplicity k a.rep b.rep c.rep *
        (if SimpleClass.map F (fun X _ => simple_map_of_full k F X) c = w then 1 else 0) := by
  let ea := SimpleClass.repMapIso F (fun X _ => simple_map_of_full k F X) a
  let eb := SimpleClass.repMapIso F (fun X _ => simple_map_of_full k F X) b
  unfold fusionMultiplicity
  rw [(Linear.homCongr k (Iso.refl w.rep)
    ((ea ⊗ᵢ eb) ≪≫ Functor.Monoidal.μIso F a.rep b.rep)).finrank_eq]
  exact SimpleClass.finrank_out_hom_map_obj k F w (a.rep ⊗ b.rep)

end Monoidal

namespace Center
open CategoryTheory.Center

section Embedding

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [AdmitsFusion k C] [AdmitsFusion k (Center C)]

/-- The map `[X] ↦ [(X, c_{X,–})]` from the classes of simple objects of a braided fusion
category `C` to those of its Drinfeld centre, a fusion category itself, induced by the embedding
`Center.ofBraided C`. -/
noncomputable def ofBraidedClass (a : SimpleClass C) : SimpleClass (Center C) :=
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  SimpleClass.mapOfFull k (Center.ofBraided C) a

/-- The map from the classes of simple objects of a braided fusion category to those of its
Drinfeld centre is injective. -/
theorem ofBraidedClass_injective :
    Function.Injective (ofBraidedClass k : SimpleClass C → SimpleClass (Center C)) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.mapOfFull_injective k (Center.ofBraided C)

/-- The class of the unit object of a braided fusion category is sent to the class of the unit
object of the Drinfeld centre. -/
theorem ofBraidedClass_unit :
    ofBraidedClass k (SimpleClass.unit C k) = SimpleClass.unit (Center C) k := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.mapOfFull_unit k (Center.ofBraided C)

/-- The map from the classes of simple objects of a braided fusion category to those of its
Drinfeld centre commutes with the passage to the dual class. -/
theorem ofBraidedClass_dual (a : SimpleClass C) :
    ofBraidedClass k (SimpleClass.dual k a) = SimpleClass.dual k (ofBraidedClass k a) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  exact SimpleClass.mapOfFull_dual k (Center.ofBraided C) a

/-- **The fusion rules of a braided fusion category inside its Drinfeld centre.** The class `w`
of simple objects of the centre occurs in the product of the images of the classes `a` and `b`
of `C` with multiplicity the sum of the `N_{a b}^c` over the classes `c` of `C` with
image `w`. -/
theorem fusionCoeff_out_ofBraidedClass [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass (Center C))] (a b : SimpleClass C)
    (w : SimpleClass (Center C)) :
    fusionMultiplicity k (ofBraidedClass k a).rep (ofBraidedClass k b).rep w.rep =
      ∑ c : SimpleClass C, fusionMultiplicity k a.rep b.rep c.rep *
        (if ofBraidedClass k c = w then 1 else 0) := by
  have := faithful_ofBraided (C := C)
  have := full_ofBraided (C := C)
  have := additive_ofBraided (C := C)
  have := linear_ofBraided (C := C) k
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := (Center C))
  exact SimpleClass.fusionCoeff_out_mapOfFull k (Center.ofBraided C) a b w

/-- The fusion multiplicities of the images in the Drinfeld centre of three classes of simple
objects of a braided fusion category are those of the classes. -/
theorem fusionCoeff_out_ofBraidedClass_ofBraidedClass (a b c : SimpleClass C) :
    fusionMultiplicity k (ofBraidedClass k a).rep (ofBraidedClass k b).rep (ofBraidedClass k c).rep =
      fusionMultiplicity k a.rep b.rep c.rep := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_admits k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  rw [fusionCoeff_out_ofBraidedClass, Finset.sum_eq_single c]
  · rw [ite_eq_left rfl, mul_one]
  · intro c' _ hc'
    rw [ite_eq_right fun h => hc' (ofBraidedClass_injective k h), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

end Embedding

end Center

end CatLib.TensorCategory
