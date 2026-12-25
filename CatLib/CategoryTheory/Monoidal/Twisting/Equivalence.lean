/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:45:09 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Twisting.Multiplicative

/-! # Equivalences preserving reassociation

Here we retain the comparison and require the isomorphisms to be monoidal.
All operations still work without the unit and even before the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.Twisting
open CategoryTheory Category TensorReassociation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

variable {A : TensorReassociation C} {B : TensorReassociation D} {P : TensorReassociation E}

/-- A comparison over an equivalence of underlying categories. -/
structure Strong (A : TensorReassociation C) (B : TensorReassociation D) where
  equiv : C ≌ D
  comparison : A.Comparison B equiv.functor

namespace Strong

def refl (A : TensorReassociation C) : Strong A A :=
  ⟨CategoryTheory.Equivalence.refl, identity A⟩

variable (f : Strong A B) (g : Strong B P)

def trans : Strong A P := ⟨f.equiv.trans g.equiv, f.comparison.comp g.comparison⟩

def symm : Strong B A :=
  ⟨f.equiv.symm, f.comparison.inverse f.equiv.counitIso f.equiv.fullyFaithfulFunctor⟩

/-- The underlying multiplicative equivalence. -/
def forget : Multiplicative A B := ⟨f.equiv, constraint f.comparison⟩

/-- The monoidal naturality diagram with an arbitrary underlying isomorphism. -/
def Isomorphic (g : Strong A B) : Prop :=
  ∃ a : f.equiv.functor ≅ g.equiv.functor, ∀ X Y,
    (f.comparison.μ X Y).hom ≫ a.hom.app (A.tensor X Y) =
    B.map (a.hom.app X) (a.hom.app Y) ≫ (g.comparison.μ X Y).hom

instance setoid : Setoid (Strong A B) where
  r := Isomorphic
  iseqv := {
    refl f := ⟨Iso.refl _, fun X Y => by
      simp only [Iso.refl_hom, NatTrans.id_app, B.map_id, comp_id, id_comp]⟩
    symm := by
      rintro f g ⟨a,h⟩
      refine ⟨a.symm, fun X Y => ?_⟩
      change _ ≫ a.inv.app _ = B.map (a.inv.app X) (a.inv.app Y) ≫ _
      apply (cancel_mono (a.hom.app _)).mp
      rw [assoc, assoc, Iso.inv_hom_id_app, comp_id, h, ← assoc,
        B.map_comp, Iso.inv_hom_id_app, Iso.inv_hom_id_app, B.map_id, id_comp]
    trans := by
      rintro f g j ⟨a,h⟩ ⟨b,k⟩
      refine ⟨a ≪≫ b, fun X Y => ?_⟩
      simp only [Iso.trans_hom, NatTrans.comp_app, ← B.map_comp, assoc]
      rw [← assoc, h, assoc, k] }

theorem Isomorphic.comp {f f' : Strong A B} {g g' : Strong B P}
    (h : f.Isomorphic f') (k : g.Isomorphic g') : (f.trans g).Isomorphic (f'.trans g') := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨CategoryTheory.Functor.isoWhiskerRight a g.equiv.functor ≪≫
    CategoryTheory.Functor.isoWhiskerLeft f'.equiv.functor b, fun X Y => ?_⟩
  let F := f.equiv.functor
  let G := g.equiv.functor
  let F' := f'.equiv.functor
  let G' := g'.equiv.functor
  change ((g.comparison.μ _ _).hom ≫ G.map (f.comparison.μ X Y).hom) ≫
      G.map (a.hom.app (A.tensor X Y)) ≫ b.hom.app (F'.obj (A.tensor X Y)) =
    P.map (G.map (a.hom.app X) ≫ b.hom.app (F'.obj X))
      (G.map (a.hom.app Y) ≫ b.hom.app (F'.obj Y)) ≫
      (g'.comparison.μ _ _).hom ≫ G'.map (f'.comparison.μ X Y).hom
  rw [assoc, ← G.map_comp_assoc, ha, G.map_comp, assoc, ← P.map_comp, assoc,
    ← reassoc_of% hb, ← g.comparison.natural_assoc, b.hom.naturality]

theorem counit : (f.symm.trans f).Isomorphic (refl B) := by
  refine ⟨f.equiv.counitIso, fun X Y => ?_⟩
  change ((f.comparison.μ _ _).hom ≫ f.equiv.functor.map
    (f.comparison.inverseIso f.equiv.counitIso f.equiv.fullyFaithfulFunctor X Y).hom) ≫
      f.equiv.counitIso.hom.app _ = _ ≫ 𝟙 _
  rw [assoc, f.comparison.inverseIso_eq, comp_id]

end Strong

end CatLib.Twisting
