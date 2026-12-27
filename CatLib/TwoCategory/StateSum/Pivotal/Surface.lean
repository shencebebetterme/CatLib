/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:03:34 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Composition
public import CatLib.TwoCategory.Gray.PlanarPivotal
public import CatLib.TwoCategory.StateSum.Pivotal.Front

/-! # Closing a planar trace on a surface

Douglas–Reutter, Definitions 2.2.10, 2.3.1–2.3.2. Both closures below
use the source cup. The planar trace may be performed first, so the
sphericality test on identity strands suffices. We keep the stronger
surface ribbon axiom and the issue of exchanging cups for target caps
separate from this computation.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
variable {B : Type*} [Bicategory B] {X Y D : B} {f g : X ⟶ Y}

/-- Compatibility of a pseudofunctor with the chosen adjunctions.
It identifies their images on both cups and both caps. -/
def Preserves (P : Planar B) (F : B ⥤ᵖ B) :=
  ∀ {X Y : B} (f : X ⟶ Y), (P.dual (F.map f)).Comparison ((P.dual f).map F)

namespace Planar
variable (P : Bicategory.PlanarPivotal B)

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
  · exact (PlanarPivotal.unit_ofEqRight _ _).trans (u.trans (F.mapAdjunction_unit' _).symm)
  · exact (PlanarPivotal.counit_ofEqRight _ _).trans (c.trans (F.mapAdjunction_counit' _).symm)

variable [Strict B] {G : MonoidStructure B} (Q : G.actions.PlanarPivotal)

def ofStrictLeft (A : B) : Preserves (ofStrict Q.toPlanarPivotal) (leftTensor G A) :=
  preservesOfRight _ _ (Q.dual_tensorLeft A) fun f =>
    adjunction_eq Q.toPlanarPivotal (G.tensoringLeft A) f (Q.dual_tensorLeft A f)
      (Q.unit_tensorLeft A f) (Q.counit_tensorLeft A f)

def ofStrictRight (A : B) : Preserves (ofStrict Q.toPlanarPivotal) (rightTensor G A) :=
  preservesOfRight _ _ (Q.dual_tensorRight A) fun f =>
    adjunction_eq Q.toPlanarPivotal (G.tensoringRight A) f (Q.dual_tensorRight A f)
      (Q.unit_tensorRight A f) (Q.counit_tensorRight A f)

end Planar

/-- Put a coupon `u` after a cup `i` and close with the planar trace. -/
def close (P : Planar B) (F : B ⥤ᵖ B) {A : B} (i : A ⟶ F.obj X) (u : f ⟶ f) :
    𝟙 A ⟶ 𝟙 A :=
  (P.dual (i ≫ F.map f)).left (i ◁ F.map₂ u)

theorem close_cyclic (P : Planar B) (F : B ⥤ᵖ B) {A : B} (i : A ⟶ F.obj X)
    (u : f ⟶ g) (v : g ⟶ f) :
    close P F i (u ≫ v) = close P F i (v ≫ u) := by
  simp only [close, F.map₂_comp, whiskerLeft_comp]
  exact P.cyclic_left _ _

/-- Evaluate a closed two-strand diagram by first closing the inner strand. -/
theorem close_iterated {P : Planar B} {F : B ⥤ᵖ B} (c : Compatible P) (s : Preserves P F)
    {A : B} (i : A ⟶ F.obj X) (u : f ⟶ f) :
    close P F i u = close P F i ((P.dual f).left u) := by
  unfold close
  rw [(c.comp i (F.map f)).left, (c.comp i (F.map (𝟙 X))).left,
    Ambi.comp_left, Ambi.comp_left, (s f).left, (s (𝟙 X)).left,
    Ambi.map_left, Ambi.map_left, (c.identity X).left, Ambi.identity_left]

variable [Strict B] {G : MonoidStructure B}

namespace Planar
variable (P : Planar B)

/-- Front closure along `I ⟶ D ⊗ X` with the strand tensored on the left. -/
def frontCell (d : G.DualPair X D) (u : f ⟶ f) : 𝟙 G.unit ⟶ 𝟙 G.unit :=
  close P (leftTensor G D) d.coev u

/-- Back closure along `I ⟶ X ⊗ D` with the strand tensored on the right. -/
def backCell (d : G.DualPair D X) (u : f ⟶ f) : 𝟙 G.unit ⟶ 𝟙 G.unit :=
  close P (rightTensor G D) d.coev u

/-- A front closure is cyclic even before imposing sphericality. -/
theorem frontCell_cyclic (d : G.DualPair X D) (u : f ⟶ g) (v : g ⟶ f) :
    P.frontCell d (u ≫ v) = P.frontCell d (v ≫ u) :=
  close_cyclic _ _ _ _ _

/-- The scalar front trace is the image of the closed surface under the
canonical identification `End(𝟙 I) ≃ₗ[k] k`. -/
theorem front_apply (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (lin : TensorLinear k G) (d : G.DualPair X D) (u : f ⟶ f) :
    (P.front k lin d Y).tr f u = scalar k G.unit (P.frontCell d u) := rfl

end Planar

/-- Data sufficient for the two source closures in a Gray monoid.
The dual object is common to the two choices of bends. -/
structure Surface (G : MonoidStructure B) where
  planar : Planar B
  compatible : Compatible planar
  left (X : B) : Preserves planar (leftTensor G X)
  right (X : B) : Preserves planar (rightTensor G X)
  dual : B → B
  positive (X : B) : G.DualPair X (dual X)
  negative (X : B) : G.DualPair (dual X) X

namespace Surface
variable (S : Surface G)

/-- Front surface evaluation `TrF(u)` using the source cup. -/
def front (u : f ⟶ f) := S.planar.frontCell (S.positive X) u

/-- Back surface evaluation `TrB(u)` using the source cup. -/
def back (u : f ⟶ f) := S.planar.backCell (S.negative X) u

/-- Trace equality on identity strands as in DR 2.3.2. The pivotal laws of DR 2.2.4 are separate. -/
def Spherical : Prop := ∀ (X : B) (u : 𝟙 X ⟶ 𝟙 X), S.front u = S.back u

/-- The inner front strand can be evaluated first. -/
theorem front_left (u : f ⟶ f) : S.front u = S.front ((S.planar.dual f).left u) :=
  close_iterated S.compatible (S.left _) _ u

/-- The inner back strand can be evaluated first. -/
theorem back_left (u : f ⟶ f) : S.back u = S.back ((S.planar.dual f).left u) :=
  close_iterated S.compatible (S.right _) _ u

/-- Testing the identity strands suffices for every closed coupon. -/
theorem spherical_iff :
    S.Spherical ↔ ∀ {X Y : B} {f : X ⟶ Y} (u : f ⟶ f), S.front u = S.back u := by
  refine ⟨fun h _ _ _ u => ?_, fun h X u => h u⟩
  rw [S.front_left u, S.back_left u, h _]

/-- The two families of cusps supply both sides of object rigidity. -/
theorem hasDuals (S : Surface G) : G.HasDuals where
  left X := ⟨_, ⟨S.negative X⟩⟩
  right X := ⟨_, ⟨S.positive X⟩⟩

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
  (lin : TensorLinear k G)

/-- Cyclic scalar trace of the surface closure. -/
def trace (X Y : B) : CyclicTrace k (X ⟶ Y) k := S.planar.front k lin (S.positive X) Y

/-- Sphericality identifies the scalar trace with the back evaluation. -/
theorem trace_back (hs : S.Spherical) (u : f ⟶ f) :
    (S.trace k lin X Y).tr f u = scalar k G.unit (S.back u) :=
  congrArg (scalar k G.unit) (S.spherical_iff.mp hs u)

/-- Nondegeneracy is independent of the comparison with the back closure. -/
theorem radical (f g : X ⟶ Y) : (S.trace k lin X Y).radical f g = ⊥ :=
  S.planar.radical_front k lin _ _ _

include lin in
/-- A closed simple strand gives a nonzero scalar in either orientation. -/
theorem back_dimension_ne_zero (hs : S.Spherical) (f : X ⟶ Y) [Simple f] :
    scalar k G.unit (S.back (𝟙 f)) ≠ 0 := by
  rw [← S.trace_back k lin hs]
  exact S.planar.dimension_ne_zero k lin (S.positive X) f

end Surface

/-- Given a Gray fusion structure, any planar choices already yield
nondegenerate scalar closures. The right dual is selected from rigidity. -/
theorem fusion_trace (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] (h : IsFusion k G) (P : Planar B) (X Y : B) :
    letI := h.finite
    letI := h.simple
    ∃ (D : B) (d : G.DualPair X D), ∀ f g : X ⟶ Y, (P.front k h.linear d Y).radical f g = ⊥ := by
  let := h.finite
  let := h.simple
  obtain ⟨D,⟨d⟩⟩ := h.rigid.right X
  exact ⟨D,d,P.radical_front k h.linear d⟩
end CatLib.TwoCategory.StateSum
