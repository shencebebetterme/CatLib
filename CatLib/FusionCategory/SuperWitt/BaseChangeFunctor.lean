/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:09:53 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Specialization.Functor
public import CatLib.CategoryTheory.Linear.Specialization.Realization
public import CatLib.FusionCategory.SuperWitt.CenterTransfer
public import CatLib.FusionCategory.SuperWitt.Fullness

/-!
# Braided functors over a common form

A comparison functor over a common form realizes scalar extension on
each morphism space. This permits descending braided embeddings over
algebraically closed fields by specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ScalarExtension
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts ScalarExtension.linear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {K L : Type*} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
    {B C : Type*} [Category* B] [Category* C]
    [BraidedFusionCategory K B] [BraidedFusionCategory L C]

namespace BraidedBaseChange
variable (a : BraidedBaseChange K L B C)
local notation "F" => a.F

private theorem simple_map (i j : SimpleClass B) (u : (F).obj i.rep ⟶ (F).obj j.rep) :
    ∃ (f : i.rep ⟶ j.rep) (c : L), u = c • (F).map f := by
  by_cases eq : i = j
  · subst j
    have h := IsFiniteSemisimple.simple_of_end_finrank_one L
      (IsMultifusionCategory.semisimple (k := L) ((F).obj i.rep))
      ((a.finrank _ _).symm.trans (by simp [simpleClass_hom_finrank]))
    obtain ⟨c,eq⟩ := endomorphism_simple_eq_smul_id L u
    exact ⟨𝟙 _,c,by rw [(F).map_id,eq]⟩
  have z := (a.finrank i.rep j.rep).symm.trans
    (by simp [simpleClass_hom_finrank,eq] : Module.finrank K (i.rep ⟶ j.rep) = 0)
  let := Module.finrank_zero_iff.mp z
  exact ⟨0,0,Subsingleton.elim ..⟩

theorem realizes :
    letI := a.field.toAlgebra
    Nonempty (Realizes K L (F)) := by
  let := a.field.toAlgebra
  let : Linear.IsFiniteSemisimple K B :=
    Linear.IsFiniteSemisimple.of_finiteAbelian K B (IsMultifusionCategory.semisimple (k := K))
  suffices h : ∀ X Y : B, ∃ g : (L ⊗[K] (X ⟶ Y)) ≃ₗ[L] ((F).obj X ⟶ (F).obj Y),
      ∀ f, g (1 ⊗ₜ[K] f) = (F).map f by
    choose g hg using h
    exact ⟨⟨g, fun {X Y} => hg X Y⟩⟩
  intro X Y
  let T := (F).obj X ⟶ (F).obj Y
  let : Module K T := Module.compHom T (algebraMap K L)
  let : IsScalarTower K L T := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : (X ⟶ Y) →ₗ[K] T :=
    { toFun := (F).map
      map_add' := fun _ _ => (F).map_add
      map_smul' := fun r g => a.map_smul r g }
  let g := f.liftBaseChange L
  have onto : Function.Surjective g := by
    intro u
    obtain ⟨d⟩ := SimpleClass.nonempty_decomposition X
    obtain ⟨e⟩ := SimpleClass.nonempty_decomposition Y
    choose v c h using fun i j =>
      a.simple_map (d.idx i) (e.idx j) ((F).map (d.ι i) ≫ u ≫ (F).map (e.π j))
    refine ⟨∑ j, ∑ i, c i j ⊗ₜ[K] (d.π i ≫ v i j ≫ e.ι j), ?_⟩
    have pair (i) (j) :
        g (c i j ⊗ₜ[K] (d.π i ≫ v i j ≫ e.ι j)) =
        (F).map (d.π i) ≫ ((F).map (d.ι i) ≫ u ≫ (F).map (e.π j)) ≫ (F).map (e.ι j) := by
      rw [h,Linear.smul_comp,Linear.comp_smul]
      exact (LinearMap.liftBaseChange_tmul ..).trans
        (congrArg (c i j • ·) (by change (F).map _ = _; rw [Functor.map_comp,Functor.map_comp]))
    have total := congrArg₂ (fun x y => x ≫ u ≫ y)
      (d.sum_map_π_comp_map_ι (F)) (e.sum_map_π_comp_map_ι (F))
    simpa only [map_sum,pair,Preadditive.sum_comp,Preadditive.comp_sum,Category.assoc,
      Category.id_comp,Category.comp_id] using total
  have bij := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := g)
    ((Module.finrank_baseChange ..).trans (a.finrank X Y))).mpr onto
  exact ⟨LinearEquiv.ofBijective g ⟨bij,onto⟩,fun t => f.liftBaseChange_one_tmul L t⟩

end BraidedBaseChange

open FusionCenter
attribute [local instance] ClosedSimpleClasses.fusionCategory
variable {L : Type} [Field L] [IsAlgClosed L] [CharZero K] [CharZero L]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory L C]

/-- A transparent odd line of Drinfeld dimension `−1` rules out the
Tannakian alternative after a change of field. -/
theorem CommonBraidedForm.slight (r : CommonBraidedForm K L B C) (s : SuperCenter K B) :
    IsSlightlyDegenerate L C := by
  let := SimpleClass.fintype K B
  let := SimpleClass.fintype L C
  let := FusionCategory.simpleUnit (C := B) K
  let Z := centralizerClasses L (⊤ : ObjectProperty C)
  have d : Z.fpDim = 2 := by rw [← r.fpDim_pull,r.pull_center,s.center_dimension]
  rcases slight_or_center_tannakian d with h|h
  · exact h
  let X := s.F.obj (SVec.oddLine K)
  let : Simple X := ((SVec.oddLine_invertible K).map s.F).simple
  let i := SimpleClass.of X
  let e : i.rep ≅ X := SimpleClass.repOfIso X
  have mem : Z.property (r.labels i).rep := by
    apply (Z.simple_rep _).mpr
    change (r.pull Z).mem i
    unfold Z
    rw [r.pull_center]
    intro V _
    exact (((s.transparent X).mp (s.F.obj_mem_essImage (SVec.oddLine K)) V).symm.of_mono_right e.hom).symm
  have neg : drinfeldDimension L (r.labels i).rep = ((-1:ℤ) : L) := by
    apply (r.drinfeld_int i _).mp
    have q : drinfeldDimension K i.rep = drinfeldDimension K X :=
      quantumDimension_conjugate K e _ _ (drinfeldIso_natural e.hom)
    rw [q,drinfeldDimension_map,SVec.drinfeldDimension_oddLine]
    norm_num
  let V : Z.Category := ⟨_,mem⟩
  obtain ⟨n,a⟩ := h.symmetricDimension_nat V
  rw [symmetricDimension_eq_drinfeldDimension, ← drinfeldDimension_map L Z.property.ι] at a
  change drinfeldDimension L (r.labels i).rep = _ at a
  have b : (-1:ℤ) = n := by exact_mod_cast neg.symm.trans a
  omega

end CatLib
