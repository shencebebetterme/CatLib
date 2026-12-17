/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:25:42 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.PointedFunctors
public import CatLib.GroupTheory.SymmetricMultiplier
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Faithfulness on the invertible simples of a braided pointed category

The scalar defect of a natural isomorphism between two braided tensor
functors is symmetric. Over an algebraically closed field it can be
removed by rescaling the isomorphism on each simple object (EGNO 8.4.12).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

set_option backward.isDefEq.respectTransparency false

section Defect
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D]
    [Preadditive D] [Linear k D] {F H : C ⥤ D} [F.Braided] [H.Braided]
    {e : F ≅ H} {X Y : C} {a b : kˣ}

/-- The braiding interchanges the two inputs of a tensor defect. -/
theorem TensorDefect.braided_symm (h : TensorDefect e X Y a) : TensorDefect e Y X a := by
  unfold TensorDefect at *
  apply (cancel_epi (β_ (F.obj X) (F.obj Y)).hom).mp
  rw [← Functor.LaxBraided.braided_assoc, e.hom.naturality, ← Category.assoc, h,
    Linear.smul_comp, Category.assoc, Functor.LaxBraided.braided, ← Category.assoc,
    BraidedCategory.braiding_naturality, Category.assoc, Linear.comp_smul]

/-- A nonzero tensor product determines its scalar defect uniquely. -/
theorem TensorDefect.scalar_unique (h : TensorDefect e X Y a) (h' : TensorDefect e X Y b)
    (nz : 𝟙 (H.obj (X ⊗ Y)) ≠ 0) : a = b := by
  let t := (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ H X Y
  have nt : t ≠ 0 := fun z => nz (by simpa only [z, Limits.comp_zero] using (IsIso.inv_hom_id t).symm)
  exact Units.ext (smul_left_injective k nt (h.symm.trans h'))

end Defect

/-- The isomorphism class of a linear braided tensor functor from a pointed
fusion category is determined by its values on the simple objects. -/
theorem exists_monoidalIso_of_braided_simpleIso (k : Type*) [Field k] [IsAlgClosed k]
    {C D : Type*} [Category* C] [Category* D] [PointedFusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D] (F H : C ⥤ D)
    [F.Additive] [F.Linear k] [F.Braided] [H.Additive] [H.Linear k] [H.Braided]
    (simpleIso : ∀ i : SimpleClass C, Nonempty (F.obj i.rep ≅ H.obj i.rep)) :
    ∃ f : F ≅ H, f.hom.IsMonoidal := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let pt := (inferInstance : PointedTensorCategory k C).pointed
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let e := Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k) ss F H
    (fun i => (simpleIso i).some)
  let G := (Skeleton C)ˣ
  let l : G ≃ SimpleClass C := (simpleClassEquivTensorUnits pt).symm
  let X (a : G) := (l a).rep
  have degree (a : G) : toSkeleton (X a) = (a : Skeleton C) := by
    exact (simpleClassEquivTensorUnits_val pt (l a)).symm.trans (congrArg Units.val (l.symm_apply_apply a))
  let prod (a b : G) : X a ⊗ X b ≅ X (a*b) :=
    (toSkeleton_eq_toSkeleton_iff.mp (by rw [Skeleton.toSkeleton_tensorObj, degree, degree, degree]; rfl)).some
  have inv (a : G) := pt (X a) inferInstance
  choose j hj using fun a b => exists_tensorDefect k e (inv a) (inv b)
  have cocycle (a b t : G) : j a b * j (a*b) t = j b t * j a (b*t) := by
    let : Simple (H.obj (X a ⊗ X b ⊗ X t)) := (((inv a).tensor ((inv b).tensor (inv t))).map H).simple
    exact (hj a b).cocycle ((hj (a*b) t).of_iso (prod a b) (Iso.refl _))
      (hj b t) ((hj a (b*t)).of_iso (Iso.refl _) (prod b t)) (id_nonzero _)
  have symmetric (a b : G) : j a b = j b a := by
    let : Simple (H.obj (X b ⊗ X a)) := (((inv b).tensor (inv a)).map H).simple
    exact (hj a b).braided_symm.scalar_unique (hj b a) (id_nonzero _)
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨u,hu⟩ := AbelianThreeCocycle.exists_gauge_of_symmetric j cocycle symmetric
  let f := Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k) ss F H
    (fun i => scaleIsoByUnit (u (l.symm i))⁻¹ (e.app i.rep))
  have app (a : G) : f.hom.app (X a) = (((u a)⁻¹ : kˣ) : k) • e.hom.app (X a) := by
    simp [f, X, scaleIsoByUnit]
  refine ⟨f, isMonoidal_of_simple_pairs ss f ?_⟩
  intro i m
  obtain ⟨a,rfl⟩ := l.surjective i
  obtain ⟨b,rfl⟩ := l.surjective m
  have onProduct : f.hom.app (X a ⊗ X b) = (((u (a*b))⁻¹ : kˣ) : k) • e.hom.app (X a ⊗ X b) := by
    apply (cancel_mono (H.map (prod a b).hom)).mp
    rw [← f.hom.naturality, app, Linear.comp_smul, Linear.smul_comp, e.hom.naturality]
  have t := (hj a b).rescale (b := (u a)⁻¹) (c := (u b)⁻¹) (d := (u (a*b))⁻¹) (app a) (app b) onProduct
  have one : j a b * (u (a*b))⁻¹ / ((u a)⁻¹ * (u b)⁻¹) = 1 := by
    rw [hu, div_mul_eq_mul_div, mul_inv_cancel, one_div, mul_inv, div_self']
  rw [one] at t
  simpa only [TensorDefect, Units.val_one, one_smul] using t

end CatLib
