/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:58:18 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.ProjectionComparison
public import CatLib.FusionCategory.AugmentedUniqueness
public import CatLib.FusionCategory.CondensationComparisons
public import CatLib.FusionCategory.RelativeCondensation

/-! # Descent in stages

Given an extension of connected étale algebras and compatible monoidal
projections for the two steps, the character of the composite determines
its descent. Thus direct and successive condensation agree by a monoidal
natural isomorphism. Only the direct functor must be dominant.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 4096

variable {k : Type*} [Field k] [IsAlgClosed k] {C D P : Type*}
    [Category* C] [Category* D] [Category* P]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k P]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory P]
    {A B : C} [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)
    (u : A ⟶ B) [IsMonHom u] {Z : D} [MonObj Z] [IsCommMonObj Z]
    (E : LinearBraidedEquivalence k (LocalModules A) D)
    (i : E.equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Mon.mk Z)
    (K : C ⥤ P) [K.Braided] [K.Additive] [K.Linear k]
    (tr : ∀ X : C, Centralizes X B) (dom : IsDominant K)
    (χ : K.mapMon.obj (Mon.mk B) ⟶ Mon.trivial P)
    (dim : fusionGlobalFPDim (C := C) k / fusionFPDim k B = fusionGlobalFPDim (C := P) k)
    (F : C ⥤ D) [F.LaxMonoidal] (G : D ⥤ P) [G.LaxMonoidal]
    (J : LocalModules Z ⥤ P) [J.Monoidal]
    (a : K ⟶ F ⋙ G) [a.IsMonoidal]
    (p : forget A ⋙ F ⟶ E.equiv.functor) [p.IsMonoidal]
    (q : forget Z ⋙ G ⟶ J) [q.IsMonoidal]
    (w : a.app B ≫ G.map (p.app (fromExtension u).X ≫ i.hom.hom) ≫
      q.app (𝟙_ (LocalModules Z)) = χ.hom ≫ ε J)

local notation "T" => augmentedEquivalence K tr hb dom χ dim
local notation "N" => relativeCondensation ha u E hb i

/-- The comparison identifies the direct projection with the composite
of both stage projections. This property also singles out the comparison
among arbitrary natural transformations. -/
def descentWithProjection :
    { b : (T).equiv.functor ≅ (N).equiv.functor ⋙ J //
      b.hom.IsMonoidal ∧ ∀ X,
        (augmentedProjection K tr hb dom χ dim).app X ≫ b.hom.app X =
          a.app ((forget B).obj X) ≫ G.map (p.app ((restrictScalars u).obj X)) ≫
            G.map ((relativeCondensationForget (Z := Z) ha u E hb i).inv.app X) ≫
              q.app ((N).equiv.functor.obj X) } := by
  letI := braidedFusion k A ha
  letI := (braidedFusion k A ha).rigid
  let L := fromExtension u
  letI := L.comm
  let h := fromExtension_connectedEtale k A u hb
  let R := flattenExtension ha u
  let M := E.condensationEquivalence (A := L.X) (B := Z) h.1.2 i
  let r := (flattenExtensionForget ha u).hom
  let s := (condensationForget (Z := Z) E h.1.2 i).hom
  letI : r.IsMonoidal := flattenExtensionForget_monoidal ha u
  letI : s.IsMonoidal := condensationForget_monoidal E h.1.2 i
  let v : F.obj B ⟶ Z := p.app L.X ≫ i.hom.hom
  have e : v ≫ (forget Z).map (ε M.equiv.functor) =
      p.app L.X ≫ s.app (𝟙_ (LocalModules L.X)) := by
    have b : i.hom.hom ≫ i.inv.hom = 𝟙 _ := congrArg Mon.Hom.hom i.hom_inv_id
    dsimp only [M,v]
    rw [condensation_unit,Category.assoc,b]
    rfl
  have c : K.map ((forget B).map (ε R.equiv.functor) ≫ r.app (𝟙_ (LocalModules L.X))) ≫
      a.app B ≫ G.map v ≫ q.app (𝟙_ (LocalModules Z)) = χ.hom ≫ ε J := by
    have y : (forget B).map (ε R.equiv.functor) ≫ r.app (𝟙_ (LocalModules L.X)) = 𝟙 B :=
      (congrArg (· ≫ 𝟙 B) (flattenExtension_unit ha u)).trans (Category.id_comp _)
    rw [y]
    change K.map (𝟙 B) ≫ a.app B ≫ G.map v ≫ q.app (𝟙_ (LocalModules Z)) = _
    rw [K.map_id,Category.id_comp]
    exact w
  let Q := MonoidalQuotient.stageProjection r s a p q
  letI : Q.IsMonoidal := MonoidalQuotient.stageProjection_monoidal r s a p q
  let b := MonoidalQuotient.stageProjection_unit r s a p q χ.hom v e c
  letI := (braidedFusion k L.X h).rigid
  let x := augmentedComparison K tr hb dom χ dim R.equiv.functor (M.equiv.functor ⋙ J) Q b
  letI : x.hom.IsMonoidal := augmentedComparison_monoidal K tr hb dom χ dim
    R.equiv.functor (M.equiv.functor ⋙ J) Q b
  letI : R.equiv.inverse.Monoidal := R.equiv.inverseMonoidal
  refine ⟨MonoidalQuotient.compareThrough R.equiv x,
    MonoidalQuotient.compareThrough_monoidal R.equiv x, fun X => ?_⟩
  let d := (restrictScalars u).map (R.equiv.counitInv.app X) ≫
    (flattenRestriction ha u).hom.app (R.equiv.inverse.obj X)
  have z : 𝟙 ((forget B).obj X) ≫ (forget A).map d =
      (forget B).map (R.equiv.counitInv.app X) ≫ r.app (R.equiv.inverse.obj X) := by
    unfold d
    rw [Category.id_comp, (forget A).map_comp]
    rfl
  have e' : E.equiv.functor.map d ≫ s.app (R.equiv.inverse.obj X) =
      (relativeCondensationForget (Z := Z) ha u E hb i).inv.app X := by
    simp only [relativeCondensationForget, Functor.isoWhiskerRight_inv,
      Functor.whiskerRight_app, Iso.trans_inv, NatTrans.comp_app,
      Equivalence.invFunIdAssoc_inv_app, Functor.isoWhiskerLeft_inv,
      Functor.whiskerLeft_app, Iso.symm_inv]
    exact Category.comp_id _
  have t := MonoidalQuotient.projection_compareThrough R.equiv r s a p q
    (augmentedProjection K tr hb dom χ dim) x
    (augmentedComparison_hom_app K tr hb dom χ dim R.equiv.functor (M.equiv.functor ⋙ J) Q b)
    X ((restrictScalars u).obj X) (𝟙 _) d z
  rw [K.map_id, Category.id_comp, e'] at t
  exact t

/-- The canonical comparison of direct and successive descent, together
with its tensor compatibility. The character is tested only at the
regular module of the second algebra. -/
def descentInStages :
    { b : (T).equiv.functor ≅ (N).equiv.functor ⋙ J // b.hom.IsMonoidal } := by
  let c := descentWithProjection ha hb u E i K tr dom χ dim F G J a p q w
  exact ⟨c.1, c.2.1⟩

local notation "d" => descentInStages ha hb u E i K tr dom χ dim F G J a p q w

@[reassoc] theorem descentInStages_projection (X : LocalModules B) :
    (augmentedProjection K tr hb dom χ dim).app X ≫ (d).1.hom.app X =
      a.app ((forget B).obj X) ≫ G.map (p.app ((restrictScalars u).obj X)) ≫
        G.map ((relativeCondensationForget (Z := Z) ha u E hb i).inv.app X) ≫
          q.app ((N).equiv.functor.obj X) :=
  (descentWithProjection ha hb u E i K tr dom χ dim F G J a p q w).2.2 X

/-- Compatibility with the projections forces a transformation to be the
canonical comparison. In particular it is invertible and monoidal. -/
theorem eq_descentInStages (j : (T).equiv.functor ⟶ (N).equiv.functor ⋙ J) :
    j = (d).1.hom ↔ ∀ X,
      (augmentedProjection K tr hb dom χ dim).app X ≫ j.app X =
        a.app ((forget B).obj X) ≫ G.map (p.app ((restrictScalars u).obj X)) ≫
          G.map ((relativeCondensationForget (Z := Z) ha u E hb i).inv.app X) ≫
            q.app ((N).equiv.functor.obj X) := by
  have r := descentInStages_projection ha hb u E i K tr dom χ dim F G J a p q w
  refine ⟨by rintro rfl; exact r, fun t => ?_⟩
  exact NatTrans.ext (funext fun X => (cancel_epi
    ((augmentedProjection K tr hb dom χ dim).app X)).mp ((t X).trans (r X).symm))

end CatLib.LocalModules
