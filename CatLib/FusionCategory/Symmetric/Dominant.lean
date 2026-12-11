module

public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.TensorCategory.Tannaka.SuperTrace
public import CatLib.TensorCategory.Tannaka.SuperReconstruction

/-! # Symmetric fiber functors and dominant braided functors (EGNO 9.9.31)

A symmetric tensor functor preserves the scalar obtained by closing a crossing.
A super fiber functor on its target is even on the image of a Tannakian source,
because there parity has trace equal to the ordinary dimension. Dominance
extends this identity to all subquotients.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [SymmetricCategory C] [SymmetricCategory D] (F : C ⥤ D) [F.Braided] [F.Linear k]

/-- Closing the symmetry with any exact pairing computes the scalar dimension. -/
theorem symmetricDimension_closure {A : Type*} [Category* A] [FusionCategory k A] [SymmetricCategory A]
      {U V : A} (q : ExactPairing U V) :
      q.coevaluation' ≫ (β_ U V).hom ≫ q.evaluation' = symmetricDimension k U • 𝟙 _ := by
    have h := (symmetricRibbon A).trace_eq_closure_of_pairing q (𝟙 U)
    change _ = q.coevaluation' ≫ (𝟙 U ≫ 𝟙 U) ▷ V ≫ _ at h
    simpa only [Category.id_comp, id_whiskerRight, ribbonTrace_asHom, ribbonTrace_id_eq_symmetricDimension]
      using h.symm

/-- The symmetric categorical dimension is preserved by a linear braided tensor functor. -/
theorem symmetricDimension_map (X : C) :
    symmetricDimension k (F.obj X) = symmetricDimension k X := by
  let Y := (Xᘁ : C)
  let p := mapExactPairing F X Y
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ D))
  change symmetricDimension k (F.obj X) • 𝟙 (𝟙_ D) = symmetricDimension k X • 𝟙 (𝟙_ D)
  rw [← symmetricDimension_closure k p]
  change (ε F ≫ F.map (η_ X Y) ≫ δ F X Y) ≫ (β_ (F.obj X) (F.obj Y)).hom ≫
    μ F Y X ≫ F.map (ε_ X Y) ≫ η F = _
  have cl : η_ X Y ≫ (β_ X Y).hom ≫ ε_ X Y = symmetricDimension k X • 𝟙 _ :=
    symmetricDimension_closure k (inferInstance : ExactPairing X Y)
  simp only [Category.assoc, ← Functor.LaxBraided.braided_assoc,
    Functor.Monoidal.δ_μ_assoc, ← F.map_comp_assoc, cl, F.map_smul, F.map_id,
    Linear.comp_smul, Linear.smul_comp, Category.id_comp, Functor.Monoidal.ε_η]

open Tannaka

variable [F.Additive]

/-- Tannakianity descends to a super-Tannakian target of a dominant braided functor.
The super fiber functor is allowed to have arbitrary parity. -/
theorem IsTannakian.of_dominant_of_super [CharZero k] (dom : IsDominant F)
    (source : IsTannakian k C) (target : IsSuperTannakian k D) : IsTannakian k D := by
  obtain ⟨H, _, hH⟩ := source
  obtain ⟨G, _, z, hG⟩ := target
  let := hH.preservesFiniteLimits
  let := hG.preservesFiniteLimits
  let := hG.preservesFiniteColimits
  let : H.Additive := Functor.additive_of_preserves_binary_products _
  let : G.Additive := Functor.additive_of_preserves_binary_products _
  let a : G ⟶ G := z.asIso.hom.hom
  have image (X : C) : a.app (F.obj X) = 𝟙 _ := by
    let := hG.finite (F.obj X)
    apply involution_eq_id_of_trace (X := G.obj (F.obj X)) _ (hG.square_app (F.obj X))
    have dim := (fusionFPDim_eq_finrank_of_tensorFunctor H hH.finite X).symm.trans
      (fusionFPDim_eq_finrank_of_tensorFunctor (F ⋙ G) (fun U => hG.finite (F.obj U)) X)
    have same : Module.finrank k (H.obj X) = Module.finrank k (G.obj (F.obj X)) := by
      exact_mod_cast dim
    exact (hG.pivotalDimension_eq_trace (F.obj X)).symm.trans
      ((symmetricDimension_map k F X).trans ((hH.symmetricDimension_eq_finrank X).trans (congrArg (Nat.cast : ℕ → k) same)))
  have even (Y : D) : a.app Y = 𝟙 _ := by
    obtain ⟨X, S, i, p, mi, ep⟩ := dom Y
    have hs : a.app S = 𝟙 _ := by
      apply (cancel_mono (G.map i)).mp
      rw [← a.naturality, image, Category.comp_id, Category.id_comp]
    apply (cancel_epi (G.map p)).mp
    rw [a.naturality, hs, Category.id_comp, Category.comp_id]
  let : G.Braided := { toMonoidal := inferInstance,
                        braided := fun X Y => by
                          have h := hG.braided X Y
                          change _ = (Parity.sign k (a.app X) (a.app Y) ≫ _) ≫ _ at h
                          rw [even, even, Parity.sign, tensorHom_id, tensorHom_id,
                            ← MonoidalPreadditive.add_whiskerRight, Parity.even_add_odd,
                            id_whiskerRight, Category.id_comp] at h
                          exact h }
  exact ⟨G, inferInstance, hG.toIsFiberFunctorBase⟩

/-- EGNO 9.9.31 over the complex numbers. -/
theorem isTannakian_iff_of_dominant {C D : Type*} [Category* C] [Category* D]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [SymmetricCategory C] [SymmetricCategory D]
    (F : C ⥤ D) [F.Braided] [F.Linear ℂ] [F.Additive] (dom : IsDominant F) :
    IsTannakian ℂ C ↔ IsTannakian ℂ D :=
  ⟨fun h => IsTannakian.of_dominant_of_super ℂ F dom h (isSuperTannakian_of_symmetric D),
    IsTannakian.of_braided ℂ F⟩

end CatLib
