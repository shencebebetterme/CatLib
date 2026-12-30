/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:35:09 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.LineTransport
public import CatLib.FusionCategory.FusionMultiplicity.LabelTransport
public import CatLib.FusionCategory.FusionMultiplicity.SlotBasis
public import CatLib.FusionCategory.FusionMultiplicity.TensorComparison
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import CatLib.CategoryTheory.Monoidal.TensorDefect
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso

/-! # Equality of vertex matrices detects monoidal natural isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

namespace Semisimple
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (k : Type*) [Field k] [Linear k C] [Linear k D]
  (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X)
  (F G : C ⥤ D) [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]

include split ss in
/-- Extend specified components on an arbitrary numbering by simple objects. -/
theorem iso_on_numbering {I : Type*} (e : I ≃ SimpleClass C) (X : I → C)
    (r : ∀ i, (e i).rep ≅ X i) (v : ∀ i, F.obj (X i) ≅ G.obj (X i)) :
    ∃ u : F ≅ G, ∀ i, u.hom.app (X i) = (v i).hom := by
  let w := Equiv.piCongrLeft (fun i : SimpleClass C => F.obj i.rep ≅ G.obj i.rep) e
    (fun i => F.mapIso (r i) ≪≫ v i ≪≫ G.mapIso (r i).symm)
  let u := isoOfSimpleComponents k split ss F G w
  refine ⟨u,fun i => ?_⟩
  apply (cancel_epi (F.map (r i).hom)).mp
  rw [u.hom.naturality]
  simp [u,w]

end Semisimple

namespace FusionMultiplicity.Rules.Recoupling
open CatLib.Recoupling
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}
    {P : N.Recoupling k} {F G : P.Space ⥤ P.Space}
    [F.Monoidal] [G.Monoidal] [F.Additive] [G.Additive] [F.Linear k] [G.Linear k]
    {p : I → I} {T : I → I → I → Matrix M M k}

private theorem mapped_all_vertices (j : ∀ i, F.obj (P.simpleLine i) ≅ P.simpleLine (p i))
    (l : ∀ i, G.obj (P.simpleLine i) ≅ P.simpleLine (p i))
    (e : ∀ a b c i, mapVertex F (j a) (j b) (j c) (P.slotVertex a b c i) =
      mapVertex G (l a) (l b) (l c) (P.slotVertex a b c i))
    (a b c : I) (v : P.simpleLine c ⟶ P.simpleLine a ⊗ P.simpleLine b) :
    mapVertex F (j a) (j b) (j c) v = mapVertex G (l a) (l b) (l c) v := by
  rw [← (N.slotBasis k a b c).sum_repr v,mapVertex_sum,mapVertex_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [slotBasis_apply]
  exact congrArg (_ • ·) (e a b c i)

theorem Carries.compare (f : P.Carries F p T) (g : P.Carries G p T) :
    MonoidallyIsomorphic F G := by
  obtain ⟨j,hj⟩ := f
  obtain ⟨l,hl⟩ := g
  let r (a : I) : (P.lineClasses a).rep ≅ P.simpleLine a :=
    @SimpleClass.repOfIso P.Space _ _ (P.simpleLine a) (GradedVec.simple_line k a)
  have ss : ∀ X : P.Space, IsFiniteSemisimple X := GradedVec.semisimple k
  obtain ⟨u,hu⟩ := Semisimple.iso_on_numbering (C := P.Space) k (GradedVec.isSplit k I) ss F G
    P.lineClasses P.simpleLine r (fun a => j a ≪≫ (l a).symm)
  have eq a b c := mapped_all_vertices j l
    (fun a b c i => (hj a b c i).trans (hl a b c i).symm) a b c
  have line (a b : I) :
      δ F (P.simpleLine a) (P.simpleLine b) ≫ ((j a).hom ⊗ₘ (j b).hom) =
      u.hom.app (P.simpleLine a ⊗ P.simpleLine b) ≫
        δ G (P.simpleLine a) (P.simpleLine b) ≫ ((l a).hom ⊗ₘ (l b).hom) := by
    apply Semisimple.map_ext_simple F (ss _)
    intro i v
    obtain ⟨c,rfl⟩ := P.lineClasses.surjective i
    apply (cancel_epi (F.map (r c).inv)).mp
    rw [← F.map_comp_assoc,← F.map_comp_assoc,u.hom.naturality_assoc,hu]
    have q := eq a b c ((r c).inv ≫ v)
    unfold mapVertex at q
    apply (cancel_epi (j c).inv).mp
    simpa only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc] using q
  have m (a b : I) : TensorDefect u (P.simpleLine a) (P.simpleLine b) (1 : kˣ) := by
    unfold TensorDefect
    rw [Units.val_one,one_smul,hu,hu]
    apply (cancel_mono (δ G _ _ ≫ ((l a).hom ⊗ₘ (l b).hom))).mp
    simp only [Category.assoc,← line,μ_δ_assoc,Iso.trans_hom,Iso.symm_hom,
      tensorHom_comp_tensorHom,Iso.inv_hom_id,Category.comp_id]
  refine ⟨u,isMonoidal_of_simple_pairs ss u ?_⟩
  intro i j
  obtain ⟨a,rfl⟩ := P.lineClasses.surjective i
  obtain ⟨b,rfl⟩ := P.lineClasses.surjective j
  simpa only [TensorDefect,Units.val_one,one_smul] using (m a b).of_iso (r a) (r b)

end FusionMultiplicity.Rules.Recoupling
end CatLib
