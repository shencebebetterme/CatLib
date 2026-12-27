/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:50:44 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.DeligneBraidedDescent
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import CatLib.TensorCategory.Module.Dual.RexDense

/-! # Monoidal descent by right exact density

The same tensorator diagrams as for the rigid Deligne product apply once
restriction is full for right exact functors to the chosen target.
-/
@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.IsRexDense
open CategoryTheory Limits MonoidalCategory Functor MonoidalCategory.Functor
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

universe v u
variable {k : Type*} [Field k] {X : Type*} [Category* X] [MonoidalCategory X]
    {P A : Type u} [Category.{v} P] [Category.{v} A] [Preadditive P] [Preadditive A]
    [Linear k P] [Linear k A] [MonoidalCategory P] [MonoidalCategory A]
    {U : X ⥤ P} {F : P ⥤ A} {G : X ⥤ A} [G.Monoidal]

/-- The full extension property yields a tensor structure and a monoidal
isomorphism with the prescribed restriction. -/
theorem exists_monoidal [U.Monoidal] (d : IsRexDense k U) (r : IsRexFull k U A)
    (hp : IsRightExactBilinear k (curriedTensor P))
    (ha : IsRightExactBilinear k (curriedTensor A))
    (hf : IsRightExactLinear k F) (e : U ⋙ F ≅ G) :
    ∃ _ : F.Monoidal, e.hom.IsMonoidal := by
  let i := ExteriorTensorator.comparison U F G e
  obtain ⟨j, hj⟩ := d.exists_natIso₂_of_full d r r
    (F := curriedTensorPre F) (G := curriedTensorPost F)
    ⟨fun x => hf.comp (ha.1 (F.obj x)), fun y => hf.comp (ha.2 (F.obj y))⟩
    (hp.postcomp hf) (fun x y => (i.app x).app y)
    (fun f y => NatTrans.congr_app (i.hom.naturality f) y)
    (fun x _ _ g => (i.hom.app x).naturality g)
  have hj' (x y : X) : (j.hom.app (U.obj x)).app (U.obj y) =
      (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ U x y) :=
    hj x y
  let m : F.CoreMonoidal := by
    refine Functor.CoreMonoidal.ofBifunctor
      (εIso G ≪≫ e.symm.app _ ≪≫ F.mapIso (εIso U).symm) j ?_ ?_ ?_
    · refine d.natTrans_ext₃ d d ?_ (ExteriorTensorator.associativity U F G e j hj')
      exact ⟨fun x => ⟨fun y => hf.comp (ha.1 (F.obj x ⊗ F.obj y)),
        fun z => (hf.comp (ha.1 (F.obj x))).comp (ha.2 (F.obj z))⟩,
        fun y z => (hf.comp (ha.2 (F.obj y))).comp (ha.2 (F.obj z))⟩
    · have : (F ⋙ tensorLeft (𝟙_ A)).PreservesEpimorphisms := (hf.comp (ha.1 _)).preservesEpimorphisms
      exact d.natTrans_ext (ExteriorTensorator.leftUnit U F G e j hj')
    · have : (F ⋙ tensorRight (𝟙_ A)).PreservesEpimorphisms := (hf.comp (ha.2 _)).preservesEpimorphisms
      exact d.natTrans_ext (ExteriorTensorator.rightUnit U F G e j hj')
  let : F.Monoidal := m.toMonoidal
  refine ⟨this, ⟨?_, fun x y => ?_⟩⟩
  · have hε : ε F = ε G ≫ e.inv.app _ ≫ F.map (η U) := rfl
    simp [hε]
  · have hμ : μ F (U.obj x) (U.obj y) =
        (e.hom.app x ⊗ₘ e.hom.app y) ≫ μ G x y ≫ e.inv.app (x ⊗ y) ≫ F.map (δ U x y) :=
      hj' _ _
    simp [hμ]

/-- Braiding compatibility can be tested on a dense monoidal functor. -/
theorem braided_of_comp [BraidedCategory X] [BraidedCategory P] [BraidedCategory A]
    [U.Braided] [F.Monoidal]
    (b : ∀ x y, μ (U ⋙ F) x y ≫ (U ⋙ F).map (β_ x y).hom =
      (β_ ((U ⋙ F).obj x) ((U ⋙ F).obj y)).hom ≫ μ (U ⋙ F) y x)
    (d : IsRexDense k U) (ha : IsRightExactBilinear k (curriedTensor A))
    (hf : IsRightExactLinear k F) : ∀ x y, μ F x y ≫ F.map (β_ x y).hom =
      (β_ (F.obj x) (F.obj y)).hom ≫ μ F y x := by
  let t := (Functor.curriedTensorPreIsoPost F).hom
  let p := (postcompose₂.obj F).map (DeligneTensorProduct.tensorBraiding P)
  let q := (((whiskeringLeft₂ A).obj F).obj F).map (DeligneTensorProduct.tensorBraiding A)
  have eq : t ≫ p = q ≫ (flipFunctor P P A).map t := by
    refine d.natTrans_ext₂ d (F := curriedTensorPre F)
      ⟨fun x => hf.comp (ha.1 (F.obj x)), fun y => hf.comp (ha.2 (F.obj y))⟩ fun x y => ?_
    change μ F (U.obj x) (U.obj y) ≫ F.map (β_ (U.obj x) (U.obj y)).hom =
      (β_ (F.obj (U.obj x)) (F.obj (U.obj y))).hom ≫ μ F (U.obj y) (U.obj x)
    rw [← cancel_mono (F.map (μ U y x)), Category.assoc, ← F.map_comp,
      ← Functor.LaxBraided.braided, F.map_comp, Category.assoc]
    simpa only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj, Functor.comp_map, Category.assoc] using b x y
  exact fun x y => NatTrans.congr_app (NatTrans.congr_app eq x) y

variable {F' : P ⥤ A}

omit [MonoidalCategory X] [MonoidalCategory P] [MonoidalCategory A] in
/-- Isomorphisms on a dense image extend uniquely. -/
theorem existsUnique_iso (d : IsRexDense k U) (r : IsRexFull k U A)
    (hf : IsRightExactLinear k F) (hg : IsRightExactLinear k F') (e : U ⋙ F ≅ U ⋙ F') :
    ∃! j : F ≅ F', Functor.isoWhiskerLeft U j = e := by
  obtain ⟨j, hj⟩ := d.exists_natIso_of_full r hf hg (fun x => e.app x)
    (fun g => e.hom.naturality g)
  have := hf.preservesEpimorphisms
  refine ⟨j, Iso.ext (NatTrans.ext (funext hj)), fun i hi => ?_⟩
  refine Iso.ext (d.natTrans_ext fun x => ?_)
  exact (congrArg (fun a => a.hom.app x) hi).trans (hj x).symm

/-- A comparison of strong monoidal functors is monoidal if its restriction is. -/
theorem isMonoidal_of_whiskerLeft [U.Monoidal] [F.Monoidal] [F'.Monoidal]
    (d : IsRexDense k U) (ha : IsRightExactBilinear k (curriedTensor A))
    (hf : IsRightExactLinear k F) (e : F ≅ F')
    (h : (Functor.isoWhiskerLeft U e).hom.IsMonoidal) : e.hom.IsMonoidal := by
  let p : curriedTensorPre F ⟶ curriedTensorPre F' := curriedTensorPreFunctor.map e.hom
  let q : curriedTensorPost F ⟶ curriedTensorPost F' := curriedTensorPostFunctor.map e.hom
  have eq : (Functor.curriedTensorPreIsoPost F).hom ≫ q =
      p ≫ (Functor.curriedTensorPreIsoPost F').hom := by
    refine d.natTrans_ext₂ d (F := curriedTensorPre F)
      ⟨fun x => hf.comp (ha.1 (F.obj x)), fun y => hf.comp (ha.2 (F.obj y))⟩ fun x y => ?_
    change μ F (U.obj x) (U.obj y) ≫ e.hom.app (U.obj x ⊗ U.obj y) =
      (e.hom.app (U.obj x) ⊗ₘ e.hom.app (U.obj y)) ≫ μ F' _ _
    rw [← cancel_mono (F'.map (μ U x y)), Category.assoc, ← e.hom.naturality,
      Category.assoc, ← Category.assoc]
    exact h.tensor x y
  let : IsIso (e.hom.app (𝟙_ P)) := (e.app (𝟙_ P)).isIso_hom
  exact isMonoidal_of_tensor e.hom fun x y => NatTrans.congr_app (NatTrans.congr_app eq x) y

end CatLib.TensorCategory.IsRexDense
