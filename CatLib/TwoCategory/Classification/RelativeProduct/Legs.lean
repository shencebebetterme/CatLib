/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The morphisms from the first factors of relative tensor products, over `E` along super fibre
functors and over super vector spaces.
-/
public import CatLib.TwoCategory.Classification.RelativeProduct.Along
public import CatLib.TwoCategory.Classification.RelativeProduct.Delooping
public import CatLib.TwoCategory.Classification.RelativeProduct.LegMaps

@[expose] public section
open CatLib
/-!
# Legs of relative tensor products

The morphism `x ↦ (x, 1)` from a central category over `E` to its relative tensor product along a
super fibre functor, and from a category over `sVect` to its product over `sVect`: both are natural,
and agree on restrictions.  When the second factor is a delooping, the first is a base change and
surjective on objects, and the second is a dense embedding.
-/

universe u

open CategoryTheory MonoidalCategory CatLib.TwoCategory CatLib.TensorCategory

namespace CatLib.HigherCategory.MultifusionClassification

open RelativeProduct Cells

variable {k : Type u} [Field k] [IsAlgClosed k]

section

variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsMultifusion k E]

/-- The morphism to a base change, `x ↦ (x, 1)`. -/
noncomputable def alongLeg (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
    (V : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)) : X ⟶ restricted t.functor (along X t V) :=
  leg X t.functor id V

omit [IsAlgClosed k] [AdmitsMultifusion k E] in
theorem functor_restrict {t t' : SuperFiberFunctor k E} (f : t ⟶ t')
    {Y Y' : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)} (Φ : Y ⟶ Y') :
    (restrictHom t.functor Φ ≫ (restrictAlong.map f).app Y').functor = Φ.functor := rfl

theorem alongLeg_naturality {X X' : CentralCat.{u, u} k (Fin 1) E} (Φ : X ⟶ X')
    {t t' : SuperFiberFunctor k E} (f : t ⟶ t')
    {V V' : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)} (Ψ : V ⟶ V') :
    alongLeg X t V ≫ restrictHom t.functor (alongMap Φ f Ψ) ≫
      (restrictAlong.map f).app (along X' t' V') = Φ ≫ alongLeg X' t' V' := by
  refine comp_ext ((congrArg (_ ≫ ·) (functor_restrict f (alongMap Φ f Ψ))).trans
    (firstFactor_comp id (overIdentity Φ) (spread (viaIdentity f) Ψ) rfl))
      (cell_compatIso_restrict f.iso (alongMap Φ f Ψ)) fun i e => ?_
  have h := map_legValue id (viaIdentity f) (overIdentity Φ) Ψ i e
  rw [viaIdentity_app] at h
  exact h

end

section

variable {ι κ : Type} [Subsingleton κ] (c : ι → κ)

/-- The morphism to a product over `sVect`, `y ↦ (y, 1)`. -/
noncomputable def overLeg (Y : CentralCat.{u, u} k ι (VecG.superVec k))
    (V : CentralCat.{u, u} k κ (VecG.superVec k)) : Y ⟶ overSuperVec Y (V.reindex c) :=
  ofOverIdentity (leg Y (𝟭 (VecG.superVec k)) c V)

theorem cell_compatIso_overLeg (Y : CentralCat.{u, u} k ι (VecG.superVec k))
    (V : CentralCat.{u, u} k κ (VecG.superVec k)) (i : ι) (e : (VecG.superVec k)) :
    Cells.cell (compatIso (overLeg c Y V) i e).hom =
      Cells.cell (legValue Y (𝟭 (VecG.superVec k)) c V i e) := rfl

theorem overLeg_naturality {Y Y' : CentralCat.{u, u} k ι (VecG.superVec k)}
    {V V' : CentralCat.{u, u} k κ (VecG.superVec k)} (Φ : Y ⟶ Y') (Ψ : V ⟶ V') :
    overLeg c Y V ≫ overMap Φ (CentralCat.reindexHom c Ψ) = Φ ≫ overLeg c Y' V' := by
  refine comp_ext (firstFactor_comp c (overIdentity Φ)
    (spread (𝟭 (VecG.superVec k)).leftUnitor.symm Ψ) rfl) (fun i e => ?_)
      (map_legValue c (𝟭 (VecG.superVec k)).leftUnitor.symm (overIdentity Φ) Ψ)
  exact ((congrArg (_ * ·) (cell_fn_id (overSuperVec Y' (V'.reindex c)).central i e)).trans
    (mul_one _)).symm

/-- Products over `sVect` with completed deloopings are completions. -/
theorem isDenseEmbedding_overLeg (Y : CentralCat.{u, u} k ι (VecG.superVec k))
    {V : CentralCat.{u, u} k κ (VecG.superVec k)} (hV : IsCompletedDelooping V) :
    IsDenseEmbedding (overLeg c Y V).functor :=
  IsBaseChange.isDenseEmbedding (t := 𝟭 (VecG.superVec k)) (Y := overSuperVec Y (V.reindex c))
    (isBaseChange_leg Y (𝟭 (VecG.superVec k)) c hV) (exists_retract_leg Y (𝟭 (VecG.superVec k)) c hV)

end

section

variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [SymmetricCategory E] [AdmitsMultifusion k E]

theorem alongLeg_alongToOver (t : SuperFiberFunctor k E)
    (Y V : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)) :
    alongLeg (restricted t.functor Y) t V ≫ restrictHom t.functor (alongToOver t Y V) =
      restrictHom t.functor (Y := overSuperVec Y V) (overLeg id Y V) := by
  have h₀ (i : Fin 1) (e : E) :
      Cells.cell (compatIso (restrictHom t.functor (Y := overSuperVec Y V) (overLeg id Y V)) i e).hom =
        Cells.cell (legValue Y (𝟭 (VecG.superVec k)) id V i (t.functor.obj e)) :=
    (congrArg Cells.cell (restrictIso_app t.functor (Y := overSuperVec Y V) (overLeg id Y V) i e)).trans
      (cell_compatIso_overLeg id Y V i _)
  rw [← Category.id_comp (restrictHom t.functor (Y := overSuperVec Y V) (overLeg id Y V))]
  refine comp_ext (firstFactor_comp id (𝟙 (restricted t.functor Y)) (spread
    (t₁ := 𝟭 (VecG.superVec k)) t.functor.rightUnitor.symm (𝟙 V)) rfl)
    (y := fun i e => Cells.cell (compatIso (alongToOver t Y V) i (t.functor.obj e)).hom *
      Cells.cell (((overSuperVec Y V).central.fn i).map (t.functor.rightUnitor.symm.hom.app e)))
    (fun i e => ?_) fun i e => ?_
  · refine (congrArg Cells.cell (restrictIso_app t.functor (alongToOver t Y V) i e)).trans ?_
    exact ((congrArg (_ * ·) (cell_fn_id (overSuperVec Y V).central i _)).trans (mul_one _)).symm
  · rw [h₀]
    exact map_legValue id (t₁ := 𝟭 (VecG.superVec k)) t.functor.rightUnitor.symm
      (𝟙 (restricted t.functor Y)) (𝟙 V) i e

variable (X : CentralCat.{u, u} k (Fin 1) E) (t : SuperFiberFunctor k E)
  {V : CentralCat.{u, u} k (Fin 1) (VecG.superVec k)} (hV : IsDelooping V)

include hV

/-- Relative tensor products with deloopings are base changes. -/
theorem isBaseChange_alongLeg :
    IsBaseChange (t := t.functor) (Y := along X t V) (alongLeg X t V) :=
  isBaseChange_leg X t.functor id hV.isCompletedDelooping

theorem alongLeg_surjective : Function.Surjective ((alongLeg X t V).functor.obj 0 0) := fun P =>
  have := hV.subsingleton 0 0
  ⟨Pair.fst (D := restricted t.functor V) P,
    Pair.ext' (D := restricted t.functor V) rfl (Subsingleton.elim _ _)⟩

end

end CatLib.HigherCategory.MultifusionClassification
