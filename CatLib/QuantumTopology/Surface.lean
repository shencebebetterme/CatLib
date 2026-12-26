/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:41:09 +08:00
-/
module

public import CatLib.QuantumTopology.Gray
public import CatLib.QuantumTopology.Planar
public import CatLib.TwoCategory.StateSum.Pivotal.InvolutiveSurface
public import CatLib.TwoCategory.StateSum.Pivotal.RibbonSpherical
public import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.Lemmas.DouglasReutter.Dimension.FactorisationWeight

/-! # The CatLib surface attached to semistrict pivotal data

Both tensor pseudofunctors preserve the two adjunctions. The evaluation
at the dual object is the transported negative cap. Thus the two target
closures are exactly the front and back traces used in the 10j action.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray SemistrictMonoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {B : Type*} [Bicategory B]

namespace Planar
variable (P : Bicategory.PlanarPivotal B) {X Y : B}

theorem map_ofEqRight (F : B ⥤ᵖ B) {f : X ⟶ Y} {g r : Y ⟶ X}
    (d : Bicategory.Adjunction f g) (p : g = r)
    {a : F.obj Y ⟶ F.obj X} (q : a = F.map g)
    (b : Bicategory.Adjunction (F.map f) a) (hb : b.ofEqRight q = F.mapAdjunction d) :
    b.ofEqRight (q.trans (congrArg F.map p)) = F.mapAdjunction (d.ofEqRight p) := by
  subst r
  exact hb

/-- Preservation of the chosen right adjunction automatically transports
the reverse adjunction of the ambidextrous pair. -/
def preservesOfRight (F : B ⥤ᵖ B)
    (e : ∀ {X Y : B} (f : X ⟶ Y), P.dual (F.map f) = F.map (P.dual f))
    (h : ∀ {X Y : B} (f : X ⟶ Y), (P.adj (F.map f)).ofEqRight (e f) =
      F.mapAdjunction (P.adj f)) : Preserves (ofStrict P) F := by
  intro X Y f
  let d : Biadjunction (F.map f) (F.map (P.dual f)) :=
    ⟨F.mapAdjunction (P.biadjunction f).leftAdj, F.mapAdjunction (P.adj f)⟩
  have hd : d.IsPivotal P :=
    ⟨e f, (e (P.dual f)).trans (congrArg F.map (P.dual_dual f)), h f,
      map_ofEqRight F _ _ _ _ (h (P.dual f))⟩
  have eq : (ofStrict P).dual (F.map f) = ((ofStrict P).dual f).map F :=
    dual_eq_of_isPivotal P hd
  exact eq ▸ Ambi.refl _

theorem adjunction_eq (F : StrictPseudofunctor B B) (f : X ⟶ Y)
    (e : P.dual (F.map f) = F.map (P.dual f))
    (u : (P.adj (F.map f)).unit ≫ eqToHom (congrArg (F.map f ≫ ·) e) =
      eqToHom (F.map_id X).symm ≫ F.map₂ (P.adj f).unit ≫ eqToHom (F.map_comp f (P.dual f)))
    (c : eqToHom (congrArg (· ≫ F.map f) e.symm) ≫ (P.adj (F.map f)).counit =
      eqToHom (F.map_comp (P.dual f) f).symm ≫ F.map₂ (P.adj f).counit ≫ eqToHom (F.map_id Y)) :
    (P.adj (F.map f)).ofEqRight e = F.toPseudofunctor.mapAdjunction (P.adj f) := by
  ext
  · rw [PlanarPivotal.unit_ofEqRight, u]
    simp only [Pseudofunctor.mapAdjunction, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso,
      eqToIso.hom, eqToIso.inv]
  · rw [PlanarPivotal.counit_ofEqRight, c]
    simp only [Pseudofunctor.mapAdjunction, F.mapId_eq_eqToIso, F.mapComp_eq_eqToIso,
      eqToIso.hom, eqToIso.inv]

variable [Strict B] {G : MonoidStructure B} (Q : G.semistrict.PlanarPivotal)

def ofStrictLeft (A : B) : Preserves (ofStrict Q.toPlanarPivotal) (leftTensor G A) :=
  preservesOfRight _ _ (Q.dual_tensorLeft A) fun f =>
    adjunction_eq Q.toPlanarPivotal (G.tensoringLeft A) f (Q.dual_tensorLeft A f)
      (Q.unit_tensorLeft A f) (Q.counit_tensorLeft A f)

def ofStrictRight (A : B) : Preserves (ofStrict Q.toPlanarPivotal) (rightTensor G A) :=
  preservesOfRight _ _ (Q.dual_tensorRight A) fun f =>
    adjunction_eq Q.toPlanarPivotal (G.tensoringRight A) f (Q.dual_tensorRight A f)
      (Q.unit_tensorRight A f) (Q.counit_tensorRight A f)

end Planar

namespace Surface
variable [Strict B] {G : MonoidStructure B} {P : G.semistrict.PlanarPivotal}
    (S : Pivotal P) {X Y : B} {f : X ⟶ Y}

/-- The same folds and cusps, now on the cubical tensor. -/
def strictRightDuals : RightDuals G where
  planar := Planar.ofStrict P.toPlanarPivotal
  compatible := Planar.ofStrictCompatible P.toPlanarPivotal
  left := Planar.ofStrictLeft P
  right := Planar.ofStrictRight P
  dual := S.dualObj
  positive X := ⟨S.ev X, S.coev X, S.cuspC X, S.cuspD X⟩
  twice := S.dualObj_dualObj

def ofStrict : Surface G := (strictRightDuals S).surface

theorem ofStrict_frontCap (u : f ⟶ f) :
    (ofStrict S).frontCap u = S.frontTrace u :=
  Planar.ofStrict_right P.toPlanarPivotal _

theorem ofStrict_backCap (u : f ⟶ f) :
    (ofStrict S).backCap u = S.backTrace u :=
  Planar.ofStrict_right P.toPlanarPivotal _

theorem isSpherical_iff :
    S.IsSpherical ↔ ∀ (X : B) (u : 𝟙 X ⟶ 𝟙 X),
      (ofStrict S).frontCap u = (ofStrict S).backCap u := by
  simp only [Pivotal.IsSpherical, ofStrict_frontCap, ofStrict_backCap]

theorem isSpherical_of_fourClosures (h : (ofStrict S).FourClosures) : S.IsSpherical :=
  (isSpherical_iff S).mpr fun _ u => (h u).2.1.symm.trans (h u).2.2

/-- The C5 comparison uses the coevaluation at the dual object. -/
def strictAdjointFolds : (strictRightDuals S).AdjointFolds :=
  fun A => eqToIso (S.dual_ev A)

/-- The tensor formula for evaluation gives the nested cap. -/
def strictNested : (ofStrict S).PositiveNested where
  dual_tensor := S.dualObj_tensorObj
  positive A X := by
    refine eqToIso ?_
    change S.ev (G.obj A X) =
      eqToHom (congrArg (G.obj (G.obj A X)) (S.dualObj_tensorObj A X)) ≫
      eqToHom (G.assoc_obj (G.obj A X) (S.dualObj X) (S.dualObj A)).symm ≫
      G.R (contractRight A (S.ev X)) (S.dualObj A) ≫ S.ev A
    have he : G.R (eqToHom (G.right_obj A)) (S.dualObj A) =
        G.α A G.unit (S.dualObj A) ≫
          eqToHom (congrArg (G.obj A) (G.left_obj (S.dualObj A))) := by
      rw [G.R_eq, MonoidStructure.α, eqToHom_trans]
    refine (S.ev_tensorObj A X).trans ?_
    simp only [contractRight, G.R_comp, he, Category.assoc]
    rw [← Category.assoc (G.R (G.L _ _) _), G.RL]
    simp only [MonoidStructure.α, G.R_eq, Category.assoc, eqToHom_trans_assoc]
    rfl

/-- Supply only the open mate and ribbon identities when proving sphericality
by CatLib's characteristic-zero theorem. -/
def strictPivotalData (m : (ofStrict S).MateCoherence) (r : (ofStrict S).Ribbon) :
    (ofStrict S).PivotalData :=
  (strictRightDuals S).pivotalData (strictNested S) (strictAdjointFolds S) m r

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] (h : Gray.IsPrefusion k G)

include h in
theorem isSpherical_of_mates (m : (ofStrict S).MateCoherence) (r : (ofStrict S).Ribbon) :
    S.IsSpherical :=
  isSpherical_of_fourClosures S (h.fourClosures_of_pivotal (strictPivotalData S m r))

end Surface
end CatLib.TwoCategory.StateSum
