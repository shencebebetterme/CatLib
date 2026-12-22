/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 04:09:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SelfDuality
public import CatLib.Models.WZW.ExceptionalThree.Extension
public import CatLib.Models.WZW.ExceptionalThree.IzumiXu

/-! # Self-duality on the two factors of the center of the graded extension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter GrothendieckRing Finset
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
open scoped Classical

theorem all_self_dual (i : SimpleClass S) : fusionDualClass ℂ i = i := by
  obtain ⟨j,rfl⟩ := labels.surjective i
  let _ := SimpleClass.fintype ℂ S
  have h := fusionMultiplicity_unit ℂ (labels j) (labels j)
  have t : fusionMultiplicity ℂ (line j) (line j) (line 0) = 1 :=
    (count j j 0).trans ((show ∀ i, table i i 0 = 1 by decide +kernel) j)
  rw [← label_zero,t] at h
  split at h
  · exact Eq.symm (by assumption)
  · norm_num at h

theorem four_self_dual (i : SimpleClass four.C) : fusionDualClass ℂ i = i := by
  obtain ⟨a,rfl⟩ := (SlTwo.SU2.labels 4).surjective i
  exact SlTwo.SU2.label_dual 4 a

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]
    (p : Witt.Product ambient four (Witt.center ℂ V))

theorem class_inj {i j : SimpleClass V} (h : of i.rep = of j.rep) : i = j := by
  let _ := SimpleClass.fintype ℂ V
  apply (compositionBasis ℂ).injective
  rwa [compositionBasis_apply,compositionBasis_apply]

include p in
theorem central_fixed (i : SimpleClass V)
    (h : ∀ j : SimpleClass V, of j.rep * of i.rep = of i.rep * of j.rep) :
    fusionDualClass ℂ i = i := by
  have w := p.central_self_dual all_self_dual four_self_dual _ h
  apply class_inj
  rw [dualHom_of,MulOpposite.unop_op] at w
  exact (of_iso (@SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ i.rep))).trans w

attribute [local instance] xuFusion

theorem even_count [Fintype (SimpleClass V)] (γ : FusionGrading ℂ V Parity)
    (G : IX ⥤ V) (ff : G.FullyFaithful) (e : γ.component ℂ V 1 = G.essImage) :
    (univ.filter (fun i => γ.degree i = 1)).card = 4 := by
  let E := equivalenceToFullImage G ff (γ.component ℂ V 1) (fun Z => by rw [e])
  let l := (ixLabels.trans (SimpleClass.equivOfEquivalence E)).trans (γ.componentSimpleEquiv 1)
  rw [← Fintype.card_subtype,←Fintype.card_congr l,Fintype.card_fin]

end CatLib.WZW.ExceptionalThree
