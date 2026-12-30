/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:46:04 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Relabel
public import CatLib.FusionCategory.FusionMultiplicity.LineTransport

/-! # Vertex matrices of relabeling equivalences -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Relabel
open CategoryTheory MonoidalCategory CatLib.Recoupling CatLib.FusionChannels
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I J M k : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype M] [DecidableEq M] [Field k] {N : Rules I M} {P : Rules J M}
    (e : N.Relabel P)

private theorem tensorator_vertex (a b c : I) (i : M) :
    (e.lineIso c (e.equiv c) rfl).hom ≫ (GradedVec.reindex e.equiv).functor.map
      (P.slotVertex k (e.equiv a) (e.equiv b) (e.equiv c) (e.slots a b c i)) =
    N.slotVertex k a b c i ≫
      N.tensorHom (e.lineIso a (e.equiv a) rfl).hom (e.lineIso b (e.equiv b) rfl).hom ≫
        (e.tensorIso _ _).hom := by
  apply from_line_ext
  simp only [component_comp,slotVertex_generator,tensorHom_pure,tensorIso_pure,component_map]
  exact P.slotVertex_generator k (e.equiv a) (e.equiv b) (e.equiv c) (e.slots a b c i)

theorem map_slot {A : N.Recoupling k} {B : P.Recoupling k} (h : e.Preserves A B)
    {a b c : I} {x y z : J} (ha : e.equiv a = x) (hb : e.equiv b = y) (hc : e.equiv c = z)
    (i : M) :
    mapVertex (e.equivalence h).functor (e.lineIso a x ha).symm
      (e.lineIso b y hb).symm (e.lineIso c z hc).symm (B.slotVertex x y z i) =
    A.slotVertex a b c ((e.slots a b c).symm i) := by
  subst x y z
  obtain ⟨i,rfl⟩ := (e.slots a b c).surjective i
  rw [Equiv.symm_apply_apply]
  change (e.lineIso c (e.equiv c) rfl).hom ≫ (GradedVec.reindex e.equiv).functor.map
      (P.slotVertex k (e.equiv a) (e.equiv b) (e.equiv c) (e.slots a b c i)) ≫
    (e.tensorIso _ _).inv ≫
      N.tensorHom (e.lineIso a (e.equiv a) rfl).inv (e.lineIso b (e.equiv b) rfl).inv =
    N.slotVertex k a b c i
  rw [← Category.assoc,tensorator_vertex,Category.assoc,Category.assoc,
    Iso.hom_inv_id_assoc,tensorHom_comp,Iso.hom_inv_id,Iso.hom_inv_id,tensorHom_id,
    Category.comp_id]

theorem carries {A : N.Recoupling k} (p : N.Relabel N) (h : p.Preserves A A) :
    A.Carries (p.equivalence h).functor p.equiv.symm (fun a b c => Matrix.of fun i j =>
      if (p.slots (p.equiv.symm a) (p.equiv.symm b) (p.equiv.symm c)).symm i = j
        then 1 else 0) := by
  refine ⟨fun a => (p.lineIso _ a (p.equiv.apply_symm_apply _)).symm,?_⟩
  intro a b c i
  rw [map_slot]
  simp

end CatLib.FusionMultiplicity.Rules.Relabel
