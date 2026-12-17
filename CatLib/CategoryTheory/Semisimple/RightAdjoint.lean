/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # A right adjoint for restriction between split finite semisimple categories

The representing object for maps `F(X) ⟶ Y` contains one copy of each simple
`b` per basis element of `Hom(F b,Y)`. Its counit evaluates those basis maps.
The construction applies in particular to restriction from a fusion center.
-/

@[expose] public section
noncomputable section

namespace CatLib

open CatLib CategoryTheory CategoryTheory.Limits
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [LocallyFinite k C]
  {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D] [RigidCategory D]
  [MonoidalPreadditive D] [IsFusionCategory k D] [Fintype (SimpleClass D)]
  (F : D ⥤ C) [F.Additive] [F.Linear k]

attribute [local instance] Abelian.hasFiniteBiproducts

namespace SemisimpleAdjoint

private abbrev Index (Y : C) := (b : SimpleClass D) × Fin (Module.finrank k (F.obj b.rep ⟶ Y))

private abbrev family (Y : C) (i : Index k F Y) := i.1.rep

/-- The value of the right adjoint, as a finite sum of simple objects. -/
private abbrev obj (Y : C) : D :=
  SimpleClass.biproduct (fun b : SimpleClass D => Module.finrank k (F.obj b.rep ⟶ Y))

private def basis (Y : C) (b : SimpleClass D) := Module.finBasis k (F.obj b.rep ⟶ Y)

/-- Evaluate the basis element labeling each summand. -/
private def counit (Y : C) : F.obj (obj k F Y) ⟶ Y :=
  F.biproductComparison (family k F Y) ≫ biproduct.desc (fun (i : Index k F Y) => basis k F Y i.1 i.2)

private def evaluate (X : D) (Y : C) : (X ⟶ obj k F Y) →ₗ[k] (F.obj X ⟶ Y) :=
  (Linear.rightComp k _ (counit k F Y)).comp (F.mapLinearMap k)

omit [IsAlgClosed k] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D] in
private theorem eval_ι (Y : C) (b : SimpleClass D) (j : Fin (Module.finrank k (F.obj b.rep ⟶ Y))) :
    evaluate k F b.rep Y (biproduct.ι (family k F Y) ⟨b,j⟩) = basis k F Y b j := by
  let i : Index k F Y := ⟨b,j⟩
  change F.map (biproduct.ι (family k F Y) i) ≫ F.biproductComparison (family k F Y) ≫ _ = _
  rw [← F.ι_biproductComparison' (family k F Y) i]
  rw [Category.assoc, F.biproductComparison'_comp_biproductComparison_assoc]
  exact biproduct.ι_desc _ _

omit [IsAlgClosed k] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D] in
private theorem eval_surjective_rep (Y : C) (b : SimpleClass D) :
    Function.Surjective (evaluate k F b.rep Y) := by
  intro f
  let B := basis k F Y b
  refine ⟨∑ j, B.repr f j • biproduct.ι (family k F Y) ⟨b,j⟩, ?_⟩
  simpa only [map_sum, map_smul, eval_ι] using (show (∑ j, B.repr f j • B j) = f from B.sum_repr f)

omit [LocallyFinite k C] [F.Additive] [F.Linear k] in
private theorem dim_rep (Y : C) (b : SimpleClass D) :
    Module.finrank k (b.rep ⟶ obj k F Y) = Module.finrank k (F.obj b.rep ⟶ Y) := by
  let e : (b.rep ⟶ obj k F Y) ≃ₗ[k] (∀ i : Index k F Y, b.rep ⟶ i.1.rep) := {
    toFun := fun f i => f ≫ biproduct.π (family k F Y) i
    invFun := fun f => biproduct.lift (f := family k F Y) f
    left_inv := fun _ => by ext; simp
    right_inv := fun _ => by funext; simp
    map_add' := fun _ _ => by funext; simp
    map_smul' := fun _ _ => by funext; simp }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  simp [simpleClass_hom_finrank k]

omit [IsAlgClosed k] [MonoidalCategory D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory k D] in
private theorem eval_surjective_simple (Y : C) (S : D) [Simple S] :
    Function.Surjective (evaluate k F S Y) := by
  intro f
  let e := SimpleClass.repOfIso S
  obtain ⟨g, hg⟩ := eval_surjective_rep k F Y _ (F.map e.hom ≫ f)
  refine ⟨e.inv ≫ g, ?_⟩
  change F.map g ≫ counit k F Y = _ at hg
  change F.map (e.inv ≫ g) ≫ counit k F Y = _
  rw [F.map_comp, Category.assoc, hg, ← Category.assoc, ← F.map_comp]
  simp [e]

omit [LocallyFinite k C] [F.Additive] [F.Linear k] in
private theorem dim_simple (Y : C) (S : D) [Simple S] :
    Module.finrank k (S ⟶ obj k F Y) = Module.finrank k (F.obj S ⟶ Y) := by
  let e := SimpleClass.repOfIso S
  exact (Linear.homCongr k e.symm (Iso.refl _)).finrank_eq.trans
    ((dim_rep k F Y (SimpleClass.of S)).trans (Linear.homCongr k (F.mapIso e) (Iso.refl _)).finrank_eq)

private theorem eval_bijective (X : D) (Y : C) : Function.Bijective (evaluate k F X Y) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := IsMultifusionCategory.semisimple (k := k) X
  let (j : Fin n) : Simple (V j) := hV j
  let e' := F.mapIso e ≪≫ F.mapBiproduct V
  have dim : Module.finrank k (X ⟶ obj k F Y) = Module.finrank k (F.obj X ⟶ Y) := by
    rw [((Linear.homCongr k e (Iso.refl _)).trans (homFromBiproductLinearEquiv k V _)).finrank_eq,
      ((Linear.homCongr k e' (Iso.refl _)).trans (homFromBiproductLinearEquiv k _ _)).finrank_eq,
      Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun j _ => dim_simple k F Y (V j)
  suffices surj : Function.Surjective (evaluate k F X Y) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr surj, surj⟩
  intro f
  choose g hg using fun j => eval_surjective_simple k F Y (V j) (F.map (biproduct.ι V j ≫ e.inv) ≫ f)
  refine ⟨e.hom ≫ biproduct.desc g, ?_⟩
  change F.map (e.hom ≫ biproduct.desc g) ≫ counit k F Y = f
  apply (cancel_epi e'.inv).mp
  apply biproduct.hom_ext'
  intro j
  have hi : biproduct.ι (F.obj ∘ V) j ≫ e'.inv = F.map (biproduct.ι V j ≫ e.inv) := by
    change biproduct.ι _ j ≫ F.biproductComparison' V ≫ F.map e.inv = _
    rw [← Category.assoc, F.ι_biproductComparison', F.map_comp]
  simp only [← Category.assoc, hi, ← F.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_desc]
  have hj := hg j
  change F.map (g j) ≫ counit k F Y = _ at hj
  exact hj

include k in
/-- Every additive linear functor from a fusion category to a locally finite abelian
linear category has a right adjoint, constructed from simple decompositions. -/
theorem exists_rightAdjoint : ∃ I : C ⥤ D, Nonempty (F ⊣ I) := by
  let e (X : D) (Y : C) := (Equiv.ofBijective (evaluate k F X Y) (eval_bijective k F X Y)).symm
  have natural (X' X : D) (Y : C) (f : X' ⟶ X) (g : F.obj X ⟶ Y) :
      e X' Y (F.map f ≫ g) = f ≫ e X Y g := by
    apply (e X' Y).symm.injective
    rw [Equiv.symm_apply_apply]
    change _ = F.map (f ≫ e X Y g) ≫ counit k F Y
    rw [F.map_comp, Category.assoc]
    exact congrArg (F.map f ≫ ·) ((e X Y).symm_apply_apply g).symm
  exact ⟨Adjunction.rightAdjointOfEquiv e natural, ⟨Adjunction.adjunctionOfEquivRight e natural⟩⟩

end SemisimpleAdjoint
end CatLib
