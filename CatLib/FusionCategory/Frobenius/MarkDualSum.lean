/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:14:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkBlocks
public import CatLib.FusionCategory.Frobenius.PairedMates

/-! # Choosing a marked dual by summing the duals of marked summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory ℂ D] [FusionCategory ℂ E]
    {q : PivotalStructure D} {w : AbsoluteValue ℂ ℝ≥0}
attribute [local instance] Abelian.hasFiniteBiproducts
open MonoidalPreadditive FusionTree
variable {I : Type} {L : I → E} {X : E} (a : BlockFrame L X)

def BlockFrame.dualFrame : BlockFrame (fun i => ((L i)ᘁ : E)) (Xᘁ : E) where
  size := a.size
  label := a.label
  ι i := (a.π i)ᘁ
  π i := (a.ι i)ᘁ
  diag i := by rw [← comp_rightAdjointMate,a.diag,rightAdjointMate_id]
  off i j h := by
    rw [← comp_rightAdjointMate,a.off j i h.symm]
    exact Paired.zero (RightRigidCategory.rightDual _).exact (RightRigidCategory.rightDual _).exact
  total := by
    have e := Paired.sum (RightRigidCategory.rightDual X).exact (RightRigidCategory.rightDual X).exact
      (fun i => a.π i ≫ a.ι i)
    change ∑ i, (a.π i ≫ a.ι i)ᘁ = (∑ i, a.π i ≫ a.ι i)ᘁ at e
    simp only [a.total,comp_rightAdjointMate,rightAdjointMate_id] at e
    exact e

namespace SourceMark
variable {F : D ⥤ E} [F.Additive] {n : SourceNorm q w} (t : n.HasSums)
    (z : ∀ i, SourceMark F (L i))

include t in
theorem realize_sum : ∃ x : SourceMark F X,
    (∀ i, Good n (z (a.label i)) x (a.ι i)) ∧ ∀ i, Good n x (z (a.label i)) (a.π i) := by
  let V i := (z (a.label i)).src
  obtain ⟨A,e,hi,hp⟩ := t V
  let b : ∀ i, (F.obj ∘ V) i ≅ L (a.label i) := fun i => (z (a.label i)).iso
  let u : F.obj A ≅ X := F.mapIso e ≪≫ F.mapBiproduct V ≪≫ biproduct.mapIso b ≪≫ a.sumIso
  refine ⟨⟨A,u⟩,fun i => ?_,fun i => ?_⟩
  · refine ⟨biproduct.ι V i ≫ e.inv,hi i,?_⟩
    have h : F.map (biproduct.ι V i) ≫ (F.mapBiproduct V).hom =
        biproduct.ι (F.obj ∘ V) i := by
      apply (cancel_mono (F.mapBiproduct V).inv).mp
      rw [Category.assoc,Iso.hom_inv_id,Category.comp_id,Functor.mapBiproduct_inv]
      erw [biproduct.ι_desc]
    change F.map _ ≫ u.hom = _
    simp only [u,F.map_comp,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,
      ← F.map_comp_assoc,Iso.inv_hom_id,F.map_id,Category.id_comp]
    rw [← Category.assoc,h]
    simp only [biproduct.mapIso,biproduct.ι_map_assoc,BlockFrame.sumIso,biproduct.ι_desc]
    rfl
  · refine ⟨e.hom ≫ biproduct.π V i,hp i,?_⟩
    change F.map _ ≫ _ = u.hom ≫ a.π i
    have eq : a.sumIso.hom ≫ a.π i = biproduct.π (fun j => L (a.label j)) i := by
      apply (cancel_epi a.sumIso.inv).mp
      rw [Iso.inv_hom_id_assoc]
      exact (biproduct.lift_π _ _).symm
    simp only [u,F.map_comp,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,eq,
      biproduct.mapIso,biproduct.map_π,Functor.mapBiproduct_hom]
    erw [biproduct.lift_π_assoc]

end SourceMark
end CatLib.Frobenius
