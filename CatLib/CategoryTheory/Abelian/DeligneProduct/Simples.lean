/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.FullImage
public import CatLib.TensorCategory.Deligne
public import CatLib.TensorCategory.HomTensor
public import CatLib.TensorCategory.SimpleClassSum
public import CatLib.TensorCategory.SplitSimple
public import CatLib.TensorCategory.UnitScalar

@[expose] public section
open CatLib
/-!
# Simple objects of a Deligne product

The Hom isomorphisms and the finite-sum condition suffice to classify the simple
objects of the product over any splitting field. The specializations to fusion
categories over an algebraically closed field use Schur's lemma in the factors.

* `CatLib.TensorCategory.IsDeligneProduct.simple_obj`: `T (X, Y)` is simple for simple `X` and `Y`.
* `CatLib.TensorCategory.IsDeligneProduct.exists_simple_retract`: every non-zero object of `E` has a
  retract `T (X, Y)` with `X` and `Y` simple.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple

open scoped TensorProduct

universe w v u₁ u₂ u₃

namespace CatLib.TensorCategory

section Bilinear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}

namespace IsDeligneProduct

/-- A functor exhibiting a Deligne product is bilinear on morphisms. -/
theorem exists_bilinear (h : IsDeligneProduct k T) (X X' : C) (Y Y' : D) :
    ∃ B : (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')),
      ∀ f g, B f g = T.map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X' Y Y'
  exact ⟨(TensorProduct.mk k _ _).compr₂ e.toLinearMap, fun f g => he f g⟩

/-- A functor exhibiting a Deligne product is additive in each variable. -/
theorem map_sum_sum (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} {ι κ : Type*}
    (s : Finset ι) (t : Finset κ) (f : ι → (X ⟶ X')) (g : κ → (Y ⟶ Y')) :
    T.map (Prod.mkHom (∑ i ∈ s, f i) (∑ j ∈ t, g j)) =
      ∑ i ∈ s, ∑ j ∈ t, T.map (Prod.mkHom (f i) (g j)) := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  simp only [← hB, map_sum, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- A functor exhibiting a Deligne product is linear in each variable. -/
theorem map_smul_smul (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D} (a b : k)
    (f : X ⟶ X') (g : Y ⟶ Y') :
    T.map (Prod.mkHom (a • f) (b • g)) = (a * b) • T.map (Prod.mkHom f g) := by
  obtain ⟨B, hB⟩ := h.exists_bilinear X X' Y Y'
  simp only [← hB, map_smul, LinearMap.smul_apply, smul_smul, mul_comm b a]

/-- The image of a pair of scalar multiples of identities is a scalar multiple of the
identity. -/
theorem map_smul_id_smul_id (h : IsDeligneProduct k T) (a b : k) (X : C) (Y : D) :
    T.map (Prod.mkHom (a • 𝟙 X) (b • 𝟙 Y)) = (a * b) • 𝟙 (T.obj (X, Y)) := by
  rw [h.map_smul_smul]
  exact congrArg _ (T.map_id (X, Y))

/-- If all endomorphisms of `X` and of `Y` are scalar multiples of the identity, so are all
endomorphisms of `T (X, Y)`. -/
theorem exists_eq_smul_id (h : IsDeligneProduct k T) {X : C} {Y : D}
    (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X) (hY : ∀ g : Y ⟶ Y, ∃ c : k, g = c • 𝟙 Y)
    (φ : T.obj (X, Y) ⟶ T.obj (X, Y)) : ∃ c : k, φ = c • 𝟙 (T.obj (X, Y)) := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g =>
    obtain ⟨a, rfl⟩ := hX f
    obtain ⟨b, rfl⟩ := hY g
    exact ⟨a * b, by rw [he, h.map_smul_id_smul_id]⟩
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, add_smul]⟩

/-- If there is no non-zero morphism from `X` to `X'`, there is none from `T (X, Y)` to
`T (X', Y')`. -/
theorem eq_zero_of_left (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (hX : ∀ f : X ⟶ X', f = 0) (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g => rw [hX f, TensorProduct.zero_tmul, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- If there is no non-zero morphism from `Y` to `Y'`, there is none from `T (X, Y)` to
`T (X', Y')`. -/
theorem eq_zero_of_right (h : IsDeligneProduct k T) {X X' : C} {Y Y' : D}
    (hY : ∀ g : Y ⟶ Y', g = 0) (φ : T.obj (X, Y) ⟶ T.obj (X', Y')) : φ = 0 := by
  obtain ⟨e, -⟩ := h.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g => rw [hY g, TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- If `X` and `Y` are not zero, `T (X, Y)` is not zero. -/
theorem id_ne_zero (h : IsDeligneProduct k T) {X : C} {Y : D} (hX : 𝟙 X ≠ 0) (hY : 𝟙 Y ≠ 0) :
    𝟙 (T.obj (X, Y)) ≠ 0 := by
  obtain ⟨e, he⟩ := h.exists_homEquiv X X Y Y
  intro h0
  have h1 : e (𝟙 X ⊗ₜ[k] 𝟙 Y) = 0 := (he _ _).trans ((T.map_id (X, Y)).trans h0)
  exact tmul_ne_zero_of_ne_zero hX hY (e.map_eq_zero_iff.mp h1)

variable {I J : Type*} {X : I → C} {Y : J → D}

/-- The objects `T (X i, Y j)` of two Hom-orthogonal families form a Hom-orthogonal family. -/
theorem homOrthogonal (h : IsDeligneProduct k T) (oX : HomOrthogonal X) (oY : HomOrthogonal Y) :
    HomOrthogonal fun p : I × J => T.obj (X p.1, Y p.2) := by
  intro p q hpq
  have key : ∀ φ : T.obj (X p.1, Y p.2) ⟶ T.obj (X q.1, Y q.2), φ = 0 := by
    intro φ
    by_cases h1 : p.1 = q.1
    · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
      exact h.eq_zero_of_right (oY.eq_zero h2) φ
    · exact h.eq_zero_of_left (oX.eq_zero h1) φ
  exact ⟨fun f g => by rw [key f, key g]⟩

/-- If every object of `C` is a finite direct sum of members of the family `X`, and every
object of `D` one of members of `Y`, both families being Hom-orthogonal with scalar
endomorphisms, then every object of the Deligne product is a finite direct sum of objects
`T (X i, Y j)`. -/
theorem nonempty_decomposition (h : IsDeligneProduct k T) (oX : HomOrthogonal X)
    (oY : HomOrthogonal Y) (hX : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (hY : ∀ j (g : Y j ⟶ Y j), ∃ c : k, g = c • 𝟙 (Y j))
    (dX : ∀ A : C, Nonempty (Decomposition X A)) (dY : ∀ B : D, Nonempty (Decomposition Y B))
    (Z : E) : Nonempty (Decomposition (fun p : I × J => T.obj (X p.1, Y p.2)) Z) := by
  obtain ⟨n, A, B, b, ⟨hb⟩, ⟨e⟩⟩ := h.exists_biproduct Z
  let DA := fun i => (dX (A i)).some
  let DB := fun i => (dY (B i)).some
  refine Decomposition.nonempty_of_sum_comp_eq_id (h.homOrthogonal oX oY)
    (fun p => h.exists_eq_smul_id (hX p.1) (hY p.2))
    (T := Σ i : Fin n, Fin (DA i).n × Fin (DB i).n)
    (fun t => ((DA t.1).idx t.2.1, (DB t.1).idx t.2.2))
    (fun t => e.inv ≫ b.π t.1 ≫ T.map (Prod.mkHom ((DA t.1).π t.2.1) ((DB t.1).π t.2.2)))
    (fun t => T.map (Prod.mkHom ((DA t.1).ι t.2.1) ((DB t.1).ι t.2.2)) ≫ b.ι t.1 ≫ e.hom) ?_
  have key : ∀ i, ∑ t : Fin (DA i).n × Fin (DB i).n,
      (e.inv ≫ b.π i ≫ T.map (Prod.mkHom ((DA i).π t.1) ((DB i).π t.2))) ≫
        T.map (Prod.mkHom ((DA i).ι t.1) ((DB i).ι t.2)) ≫ b.ι i ≫ e.hom =
      e.inv ≫ (b.π i ≫ b.ι i) ≫ e.hom := by
    intro i
    have h1 := h.map_sum_sum (T := T) Finset.univ Finset.univ
      (fun j => (DA i).π j ≫ (DA i).ι j) (fun l => (DB i).π l ≫ (DB i).ι l)
    rw [(DA i).total, (DB i).total] at h1
    replace h1 := (T.map_id (A i, B i)).symm.trans h1
    rw [Fintype.sum_prod_type]
    calc _ = e.inv ≫ b.π i ≫ (∑ j, ∑ l, T.map (Prod.mkHom ((DA i).π j ≫ (DA i).ι j)
          ((DB i).π l ≫ (DB i).ι l))) ≫ b.ι i ≫ e.hom := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
          rw [← T.map_comp_assoc]
          rfl
      _ = _ := by rw [← h1, Category.id_comp, Category.assoc]
  rw [Fintype.sum_sigma, Finset.sum_congr rfl fun i _ => key i, ← Preadditive.comp_sum,
    ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp, Iso.inv_hom_id]

end IsDeligneProduct

end Bilinear

namespace IsDeligneProduct

section Split
variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [HasKernels C] [HasSimpleBiproducts C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [HasKernels D] [HasSimpleBiproducts D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E}
  (hT : IsDeligneProduct k T)
  (sC : ∀ i : SimpleClass C, HasScalarEnd k i.rep)
  (sD : ∀ j : SimpleClass D, HasScalarEnd k j.rep)

include hT sC sD

/-- Exterior products of simple representatives form a Hom-orthogonal family
with scalar endomorphisms that generates the target under finite sums. -/
theorem simplePairs_of_split :
    let S := fun p : SimpleClass C × SimpleClass D => T.obj (p.1.rep, p.2.rep)
    HomOrthogonal S ∧ (∀ p, HasScalarEnd k (S p)) ∧ ∀ Z : E, Nonempty (Decomposition S Z) :=
  ⟨hT.homOrthogonal SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out,
    fun p => HasScalarEnd.of_exists_smul (hT.id_ne_zero (id_nonzero _) (id_nonzero _))
      (hT.exists_eq_smul_id (sC p.1).exists_smul (sD p.2).exists_smul),
    hT.nonempty_decomposition SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
      (fun i => (sC i).exists_smul) (fun j => (sD j).exists_smul)
      (fun X => HasSimpleBiproduct.nonempty_decomposition (HasSimpleBiproducts.decompose X))
      (fun Y => HasSimpleBiproduct.nonempty_decomposition (HasSimpleBiproducts.decompose Y))⟩

end Split
end IsDeligneProduct

section Simple

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {T : C × D ⥤ E} [AdmitsMultifusion k C] [AdmitsMultifusion k D]

/-- Schur's lemma supplies the scalar endomorphisms for both factors. -/
theorem IsDeligneProduct.simplePairs (hT : IsDeligneProduct k T) :
    let S := fun p : SimpleClass C × SimpleClass D => T.obj (p.1.rep, p.2.rep)
    HomOrthogonal S ∧ (∀ p, HasScalarEnd k (S p)) ∧ ∀ Z : E, Nonempty (Decomposition S Z) := by
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
  have := AdmitsMultifusion.toHasSimpleBiproducts k (C := D)
  have := AdmitsLocallyFinite.hasKernels k C
  have := AdmitsLocallyFinite.hasKernels k D
  exact hT.simplePairs_of_split
    (fun i => HasScalarEnd.of_bijective (AdmitsLocallyFinite.bijective_algebraMap_end k i.rep))
    (fun j => HasScalarEnd.of_bijective (AdmitsLocallyFinite.bijective_algebraMap_end k j.rep))

/-- In a Deligne product of two multifusion categories, every object is a finite direct sum of the
objects `T (a, b)` for representatives `a`, `b` of the classes of simple objects of the
factors. -/
theorem IsDeligneProduct.nonempty_decomposition_out (hT : IsDeligneProduct k T) (Z : E) :
    Nonempty (Decomposition
      (fun p : SimpleClass C × SimpleClass D => T.obj (p.1.rep, p.2.rep)) Z) :=
  hT.simplePairs.2.2 Z

/-- The exterior product of the chosen representatives gives the actual
bijection on simple classes, even when the target is not given as abelian. -/
noncomputable def IsDeligneProduct.simpleEquiv (hT : IsDeligneProduct k T) :
    SimpleClass C × SimpleClass D ≃ SimpleClass E := by
  let S := fun p : SimpleClass C × SimpleClass D => T.obj (p.1.rep, p.2.rep)
  have o := hT.simplePairs.1
  have s := hT.simplePairs.2.1
  have complete := isSemisimple_of_forall_decomposition o (fun p => (s p).exists_smul)
    (fun p => (s p).id_ne_zero) hT.nonempty_decomposition_out
  let : ∀ p, Simple (S p) := complete.2.1
  exact SimpleClass.equivOfComplete S complete.2.2.1 complete.2.2.2

/-- The representative of the product class is the exterior product up to isomorphism. -/
noncomputable def IsDeligneProduct.simpleEquivRepIso (hT : IsDeligneProduct k T)
    (p : SimpleClass C × SimpleClass D) :
    (hT.simpleEquiv p).rep ≅ T.obj (p.1.rep, p.2.rep) := by
  let := simple_of_forall_decomposition hT.simplePairs.1
    (fun q => (hT.simplePairs.2.1 q).exists_smul) hT.nonempty_decomposition_out p
    (hT.simplePairs.2.1 p).id_ne_zero
  exact SimpleClass.repOfIso _

/-- The class map is bijective for any proof of simplicity of the pairs. -/
theorem IsDeligneProduct.bijective_simplePairs (hT : IsDeligneProduct k T)
    (hs : ∀ p : SimpleClass C × SimpleClass D, Simple (T.obj (p.1.rep, p.2.rep))) :
    Function.Bijective (fun p => @SimpleClass.of _ _ _ _ (hs p)) :=
  hT.simpleEquiv.bijective

/-- In a Deligne product of two multifusion categories, `T (X, Y)` is simple for simple objects `X`
and `Y`. -/
theorem IsDeligneProduct.simple_obj (hT : IsDeligneProduct k T) {X : C} {Y : D} (hX : Simple X)
    (hY : Simple Y) : Simple (T.obj (X, Y)) := by
  obtain ⟨a, ⟨ea⟩⟩ := SimpleClass.exists_iso_rep X hX
  obtain ⟨b, ⟨eb⟩⟩ := SimpleClass.exists_iso_rep Y hY
  exact Simple.of_iso (T.mapIso (ea.prod eb) ≪≫ (hT.simpleEquivRepIso (a,b)).symm)

/-- In a Deligne product of two multifusion categories, every non-zero object `Z` has a retract
`T (X, Y)` with `X` and `Y` simple: there are morphisms `g : T (X, Y) ⟶ Z` and
`p : Z ⟶ T (X, Y)` with `g ≫ p = 𝟙`. -/
theorem IsDeligneProduct.exists_simple_retract (hT : IsDeligneProduct k T) {Z : E}
    (hZ : 𝟙 Z ≠ 0) : ∃ (X : C) (Y : D) (g : T.obj (X, Y) ⟶ Z) (p : Z ⟶ T.obj (X, Y)),
      Simple X ∧ Simple Y ∧ g ≫ p = 𝟙 _ := by
  obtain ⟨DZ⟩ := hT.nonempty_decomposition_out Z
  have hn : 0 < DZ.n := by
    by_contra h0
    have h1 : DZ.n = 0 := by omega
    apply hZ
    rw [← DZ.total]
    exact Finset.sum_eq_zero fun j _ => (Fin.elim0 (h1 ▸ j))
  exact ⟨(DZ.idx ⟨0, hn⟩).1.rep, (DZ.idx ⟨0, hn⟩).2.rep, DZ.ι ⟨0, hn⟩, DZ.π ⟨0, hn⟩,
    inferInstance, inferInstance, DZ.ι_π ⟨0, hn⟩⟩

end Simple

end CatLib.TensorCategory
