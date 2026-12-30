/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:00:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.PreservesCrossing
public import CatLib.CategoryTheory.RetractImage
public import CatLib.CategoryTheory.Semisimple.IdempotentFunctor
public import CatLib.FusionCategory.DominantRetracts
public import CatLib.TensorCategory.Module.AutomaticAdditivity
import CatLib.TensorCategory.FaithfulOfFusion

/-! # Descent through a dominant functor

When the intermediate category is semisimple, every object is a retract
of an image. This detects additivity and scalar linearity of a factor.
For monoidal triangles it also detects preservation of braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsDominant
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

section Additive

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [Preadditive A] [Abelian C] [Preadditive B] {F : A ⥤ C} {U : C ⥤ B}

/-- Additivity descends through a dominant additive functor with
semisimple target. No monoidal structure on the factor is necessary. -/
theorem additive_of_comp [HasBinaryBiproducts A] [F.Additive] [(F ⋙ U).Additive]
    (dom : IsDominant F) (ss : ∀ Z : C, IsFiniteSemisimple Z) : U.Additive where
  map_add {X Y f g} := by
    obtain ⟨Z, ⟨p⟩⟩ := (IsDominant.iff_retract ss).mp dom X
    apply (cancel_epi (U.map p.r)).mp
    rw [Preadditive.comp_add, ← U.map_comp, ← U.map_comp, ← U.map_comp, Preadditive.comp_add]
    let i : Z ⟶ Z ⊞ Z := biprod.inl
    let j : Z ⟶ Z ⊞ Z := biprod.inr
    refine map_add_of_inclusions U (F.map i) (F.map j)
      (F.map biprod.fst) (F.map biprod.snd) ?_ ?_ ?_ ?_ ?_ _ _
    · simp [i, ← F.map_comp]
    · simp [i, ← F.map_comp]
    · simp [j, ← F.map_comp]
    · simp [j, ← F.map_comp]
    · rw [← F.map_add]
      exact (F ⋙ U).map_add

/-- To descend linearity it suffices to test scalar multiples of
identities on the image, then pass to retracts. -/
theorem linear_of_comp (k : Type*) [Semiring k]
    [Linear k A] [Linear k C] [Linear k B] [F.Linear k] [(F ⋙ U).Linear k]
    (dom : IsDominant F) (ss : ∀ Z : C, IsFiniteSemisimple Z) : U.Linear k := by
  apply (Functor.linear_iff k U).mpr
  intro X r
  obtain ⟨Y,⟨e⟩⟩ := (IsDominant.iff_retract ss).mp dom X
  have h : U.map (r • 𝟙 (F.obj Y)) = r • 𝟙 (U.obj (F.obj Y)) := by
    simpa only [Functor.comp_obj, Functor.comp_map, F.map_smul, F.map_id]
      using (Functor.linear_iff k (F ⋙ U)).mp inferInstance Y r
  apply (cancel_epi (U.map e.r)).mp
  have hr : (r • 𝟙 (F.obj Y)) ≫ e.r = r • e.r := by rw [Linear.smul_comp, Category.id_comp]
  rw [← U.map_comp, Linear.comp_smul, Category.comp_id, ← hr, U.map_comp, h,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

end Additive

open Functor.LaxMonoidal in
/-- In a monoidal triangle of braided functors, dominance of the first
leg with semisimple target forces the comparison to be braided. -/
@[instance_reducible] def braided_of_triangle
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory B] [Abelian D]
    {F : C ⥤ D} [F.Braided] {T : C ⥤ B} [T.Braided]
    {U : D ⥤ B} [U.Monoidal] (dom : IsDominant F) (ss : ∀ Y : D, IsFiniteSemisimple Y)
    (i : F ⋙ U ≅ T) [i.hom.IsMonoidal] : U.Braided := by
  let : i.symm.hom.IsMonoidal := inferInstanceAs i.inv.IsMonoidal
  let b := Functor.LaxBraided.ofNatIso i.symm
  have gen (X Y : C) : PreservesCrossing U (F.obj X) (F.obj Y) := by
    unfold PreservesCrossing
    apply (cancel_mono (U.map (μ F Y X))).mp
    simpa only [comp_μ, Functor.comp_map, Functor.comp_obj, Category.assoc,
      ← U.map_comp, Functor.LaxBraided.braided] using b.braided X Y
  refine { (inferInstance : U.Monoidal) with braided := fun X Y => ?_ }
  obtain ⟨A, ⟨p⟩⟩ := (IsDominant.iff_retract ss).mp dom X
  obtain ⟨B, ⟨q⟩⟩ := (IsDominant.iff_retract ss).mp dom Y
  exact (gen A B).retract p.i p.r p.retract q.i q.r q.retract

/-- A faithful linear endofunctor of a Hom-finite semisimple category
is an equivalence if it fixes the image objects of a dominant functor
up to isomorphism. The isomorphisms need not be natural. -/
theorem isEquivalence_of_fixed_images (k : Type*) [Field k]
    {C D : Type*} [Category* C] [Category* D] [Abelian D] [Linear k D]
    [∀ X Y : D, FiniteDimensional k (X ⟶ Y)] {F : C ⥤ D}
    {U : D ⥤ D} [U.Additive] [U.Linear k] [U.Faithful]
    (dom : IsDominant F) (ss : ∀ X : D, IsFiniteSemisimple X)
    (fix : ∀ Z, Nonempty (U.obj (F.obj Z) ≅ F.obj Z)) : U.IsEquivalence := by
  have r := (IsDominant.iff_retract ss).mp dom
  let : U.Full := by
    constructor
    intro X Y f
    obtain ⟨P,⟨p⟩⟩ := r X
    obtain ⟨Q,⟨q⟩⟩ := r Y
    refine SchurGenerators.map_surjective_retract U p q ?_ f
    have d := (Linear.homCongr k (fix P).some.symm (fix Q).some.symm).finrank_eq
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := U.mapLinearMap k) d).mp U.map_injective
  let : U.EssSurj := by
    constructor
    intro X
    obtain ⟨P,⟨p⟩⟩ := r X
    exact mem_essImage_of_retract (.ofFullyFaithful U)
      (p.trans (Retract.ofIso (fix P).some.symm))
  exact {}

/-- If a dominant comparison admits a tensor functor back whose
composite fixes the generators, it is an equivalence. -/
theorem isEquivalence_of_return (k : Type*) [Field k]
    {C D B : Type*} [Category* C] [Category* D] [Category* B]
    [Preadditive C] [HasBinaryBiproducts C] [Linear k C] [FusionCategory k D] [FusionCategory k B]
    {Q : C ⥤ D} [Q.Additive] [Q.Linear k] (d : IsDominant Q)
    {T : D ⥤ B} [T.Monoidal] {U : B ⥤ D} [U.Monoidal] [U.Additive]
    (dt : IsDominant T) (i : Q ⋙ T ⋙ U ≅ Q) : T.IsEquivalence := by
  let := Functor.additive_of_iso i.symm
  let := Functor.linear_of_iso k i.symm
  let : (T ⋙ U).Additive := d.additive_of_comp (IsMultifusionCategory.semisimple k)
  let : (T ⋙ U).Linear k := d.linear_of_comp k (IsMultifusionCategory.semisimple k)
  let := AdmitsFusion.ofExisting k D
  let := AdmitsFusion.ofExisting k B
  let := AdmitsTensor.simple_unit k D
  let := TensorCategory.faithful_of_isFusion k U (id_nonzero _)
  let := TensorCategory.faithful_of_isFusion k (T ⋙ U) (id_nonzero _)
  have : (T ⋙ U).IsEquivalence := d.isEquivalence_of_fixed_images k
    (IsMultifusionCategory.semisimple k) fun X => ⟨i.app X⟩
  let : T.Faithful := Functor.Faithful.of_comp T U
  let : T.Full := Functor.Full.of_comp_faithful T U
  let : T.EssSurj := by
    constructor
    intro Y
    obtain ⟨X,⟨r⟩⟩ := (IsDominant.iff_retract (IsMultifusionCategory.semisimple k)).mp dt Y
    exact mem_essImage_of_retract (.ofFullyFaithful T) r
  exact {}

end CatLib.IsDominant
