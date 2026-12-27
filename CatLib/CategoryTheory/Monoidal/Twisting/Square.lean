/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:32:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Equivalence

/-!
# Transport around a square of strong equivalences

A commuting square of tensor comparisons yields one for the two inverse
comparisons. No units or pentagon identities are needed here.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting.Strong
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    {A : TensorReassociation C} {B : TensorReassociation D}
    {P : TensorReassociation E} {Q : TensorReassociation H}
    {f g h : Strong A B}

@[refl] theorem Isomorphic.refl (f : Strong A B) : f.Isomorphic f := Setoid.refl f

@[symm] theorem Isomorphic.symm (i : f.Isomorphic g) : g.Isomorphic f := Setoid.symm (show f ≈ g from i)

theorem Isomorphic.trans (i : f.Isomorphic g) (j : g.Isomorphic h) : f.Isomorphic h :=
  Setoid.trans (show f ≈ g from i) (show g ≈ h from j)

/-- Postcomposition by an equivalence reflects monoidal isomorphism. -/
theorem cancel (v : Strong B P) (i : (f.trans v).Isomorphic (g.trans v)) :
    f.Isomorphic g := by
  obtain ⟨a,ha⟩ := i
  let F := v.equiv.functor
  let ff := v.equiv.fullyFaithfulFunctor.whiskeringRight C
  let b := ff.preimageIso (X := f.equiv.functor) (Y := g.equiv.functor) a
  have t (X : C) : F.map (b.hom.app X) = a.hom.app X :=
    NatTrans.congr_app (ff.map_preimage a.hom) X
  refine ⟨b,fun X Y => ?_⟩
  apply F.map_injective
  apply (cancel_epi (v.comparison.μ (f.equiv.functor.obj X) (f.equiv.functor.obj Y)).hom).mp
  rw [F.map_comp,F.map_comp,← v.comparison.natural_assoc,t,t,t,← assoc]
  exact ha X Y

theorem associative (f : Strong A B) (g : Strong B P) (h : Strong P Q) :
    ((f.trans g).trans h).Isomorphic (f.trans (g.trans h)) := by
  refine ⟨Iso.refl _,fun X Y => ?_⟩
  simp only [Strong.trans, Comparison.comp, CategoryTheory.Equivalence.trans_functor,
    CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.comp_map,
    Iso.refl_hom, NatTrans.id_app, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, assoc, Q.map_id, comp_id, id_comp]

theorem left_identity (f : Strong A B) : ((refl A).trans f).Isomorphic f := by
  refine ⟨Iso.refl _,fun X Y => ?_⟩
  change ((f.comparison.μ X Y).hom ≫ f.equiv.functor.map (𝟙 _)) ≫ 𝟙 _ =
    B.map (𝟙 _) (𝟙 _) ≫ (f.comparison.μ X Y).hom
  rw [B.map_id,f.equiv.functor.map_id,comp_id,comp_id,id_comp]

theorem right_identity (f : Strong A B) : (f.trans (refl B)).Isomorphic f := by
  refine ⟨Iso.refl _,fun X Y => ?_⟩
  change (𝟙 _ ≫ (f.comparison.μ X Y).hom) ≫ 𝟙 _ =
    B.map (𝟙 _) (𝟙 _) ≫ (f.comparison.μ X Y).hom
  rw [B.map_id,comp_id]

/-- Replace the two vertical equivalences of a commuting square by their inverses. -/
theorem inverse_square {v : Strong P Q} {i : Strong A P} {j : Strong B Q}
    (w : (f.trans j).Isomorphic (i.trans v)) :
    (f.symm.trans i).Isomorphic (j.trans v.symm) := by
  apply cancel v
  have s := (associative f.symm i v).trans
    (((Isomorphic.refl f.symm).comp w.symm).trans
      ((associative f.symm f j).symm.trans
        ((f.counit.comp (Isomorphic.refl j)).trans j.left_identity)))
  exact s.trans ((associative j v.symm v).trans
    (((Isomorphic.refl j).comp v.counit).trans j.right_identity)).symm

end CatLib.Twisting.Strong
