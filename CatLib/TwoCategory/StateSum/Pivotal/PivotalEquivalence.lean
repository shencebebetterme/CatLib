/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:13:10 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.DimensionPairing
public import CatLib.TwoCategory.StateSum.Pivotal.TraceTransfer

/-! # Pivotal adjoint equivalences and object dimensions

Douglas–Reutter, Remark 2.3.9. The two adjunctions on `f` form a
pivotal adjoint equivalence when the cups of each are inverse to
the caps of the other. This preserves both sphere evaluations.
An ordinary equivalence of simple objects only gives a product formula
`dim(f) ^ 2 = dim(𝟙 X) * dim(𝟙 Y)` without any choice of square root.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X Y : B} {f : X ⟶ Y}

namespace Ambi

/-- The chosen right and left adjunctions fit together as an
adjoint equivalence with `unit.inv = a.back.counit` and
`counit.inv = a.back.unit`. -/
structure IsPivotalEquivalence (a : Ambi f) : Prop where
  unit_inv : a.out.unit ≫ a.back.counit = 𝟙 (𝟙 X)
  inv_unit : a.back.counit ≫ a.out.unit = 𝟙 (f ≫ a.star)
  counit_inv : a.out.counit ≫ a.back.unit = 𝟙 (a.star ≫ f)
  inv_counit : a.back.unit ≫ a.out.counit = 𝟙 (𝟙 Y)

namespace IsPivotalEquivalence
variable {a : Ambi f} (h : a.IsPivotalEquivalence)

/-- The underlying bicategorical equivalence uses both chosen adjunctions. -/
def equivalence : Bicategory.Equivalence X Y where
  hom := f
  inv := a.star
  unit := ⟨a.out.unit, a.back.counit, h.unit_inv, h.inv_unit⟩
  counit := ⟨a.out.counit, a.back.unit, h.counit_inv, h.inv_counit⟩
  left_triangle := Iso.ext a.out.left_triangle

include h

theorem flip : a.flip.IsPivotalEquivalence :=
  ⟨h.inv_counit, h.counit_inv, h.inv_unit, h.unit_inv⟩

theorem left_id : a.left (𝟙 f) = 𝟙 (𝟙 X) := by
  rw [left, id_whiskerRight, Category.id_comp, h.unit_inv]

theorem right_id : a.right (𝟙 f) = 𝟙 (𝟙 Y) := by
  rw [right, whiskerLeft_id, Category.id_comp, h.inv_counit]

end IsPivotalEquivalence

/-- A one-sided inverse on a strand isomorphic to the identity is
two-sided, since all endomorphisms of the identity commute. -/
private theorem reverse {p : X ⟶ X} (e : 𝟙 X ≅ p)
    {u : 𝟙 X ⟶ p} {v : p ⟶ 𝟙 X} (h : u ≫ v = 𝟙 (𝟙 X)) : v ≫ u = 𝟙 p := by
  have w := sourceAction_naturality (u ≫ e.inv) (e.hom ≫ v)
  rw [sourceAction_unit] at w
  apply (cancel_epi e.hom).mp
  apply (cancel_mono e.inv).mp
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, h, Category.comp_id, Iso.hom_inv_id]
    using w.symm

/-- For an equivalence strand the two trace identities force compatibility
of its chosen cups and caps. -/
theorem pivotal_of_traces (e : Bicategory.Equivalence X Y) (a : Ambi e.hom)
    (hl : a.left (𝟙 e.hom) = 𝟙 (𝟙 X)) (hr : a.right (𝟙 e.hom) = 𝟙 (𝟙 Y)) :
    a.IsPivotalEquivalence := by
  rw [left, id_whiskerRight, Category.id_comp] at hl
  rw [right, whiskerLeft_id, Category.id_comp] at hr
  let i := rightAdjointIso e.adj a.out
  exact ⟨hl, reverse (e.unit ≪≫ e.hom ◁ᵢ i) hl,
    reverse (e.counit.symm ≪≫ i ▷ᵢ e.hom) hr, hr⟩

end Ambi

/-- Reversing an edge equivalence inverts the right planar dimension.
In particular the scalar used to rescale edge weights is nonzero. -/
theorem Planar.rightDim_equivalence_mul_inv (k : Type*) [Field k] [IsAlgClosed k]
    [∀ U V : B, Abelian (U ⟶ V)] [∀ U V : B, Linear k (U ⟶ V)]
    [LocallyFiniteSemisimple k B] {P : Planar B} (c : Compatible P)
    [SimpleObject X] [SimpleObject Y] (e : Bicategory.Equivalence X Y) :
    P.rightDim k e.hom * P.rightDim k e.inv = 1 := by
  rw [← P.rightDim_comp k c, ← P.rightDim_iso k e.unit, P.rightDim_id k c]

namespace Surface.Circular
variable [Strict B] {G : MonoidStructure B} {S : Surface G} (c : S.Circular)

include c

/-- Pivotal adjoint equivalences preserve front sphere evaluations. -/
theorem front_eq_of_pivotal (h : (S.planar.dual f).IsPivotalEquivalence) :
    S.front (𝟙 (𝟙 X)) = S.front (𝟙 (𝟙 Y)) := by
  rw [← h.left_id, ← h.right_id]
  exact (S.front_left (𝟙 f)).symm.trans (c.front_right (𝟙 f))

/-- Pivotal adjoint equivalences preserve back sphere evaluations. -/
theorem back_eq_of_pivotal (h : (S.planar.dual f).IsPivotalEquivalence) :
    S.back (𝟙 (𝟙 X)) = S.back (𝟙 (𝟙 Y)) := by
  rw [← h.left_id, ← h.right_id]
  exact (S.back_left (𝟙 f)).symm.trans (c.back_right (𝟙 f))

variable (k : Type*) [Field k] [IsAlgClosed k]
    [∀ U V : B, Abelian (U ⟶ V)] [∀ U V : B, Linear k (U ⟶ V)]
    [LocallyFiniteSemisimple k B] [SimpleObject G.unit] (lin : TensorLinear k G)

/-- Douglas–Reutter, Remark 2.3.9. The dimensions of pivotally
equivalent objects are equal, even for nonsimple endpoints. -/
theorem dim_eq_of_pivotal (h : (S.planar.dual f).IsPivotalEquivalence) :
    S.dim k lin (𝟙 X) = S.dim k lin (𝟙 Y) :=
  congrArg (scalar k G.unit) (c.front_eq_of_pivotal h)

/-- A quasi-inverse has the same dimension as the original strand. -/
theorem dim_inv (e : Bicategory.Equivalence X Y) :
    S.dim k lin e.inv = S.dim k lin e.hom :=
  (S.dim_iso k lin (rightAdjointIso e.adj (S.planar.dual e.hom).out)).trans
    (c.dim_star k lin e.hom)

/-- The product formula for an ordinary equivalence, using B.1 at the
simple intermediate object and the unit isomorphism. -/
theorem dim_equivalence_sq [SimpleObject Y] (e : Bicategory.Equivalence X Y) :
    S.dim k lin e.hom ^ 2 = S.dim k lin (𝟙 X) * S.dim k lin (𝟙 Y) := by
  have h := (S.dim_iso k lin e.unit).trans (S.dim_comp k lin e.hom e.inv)
  rw [c.dim_inv k lin e, ← sq] at h
  exact (div_eq_iff (S.F_ne_zero k lin Y)).mp h.symm

/-- With circular traces the target planar dimension determines the
strand dimension as soon as its target is simple. -/
theorem dim_rightDim [SimpleObject Y] (f : X ⟶ Y) :
    S.dim k lin f = S.planar.rightDim k f * S.dim k lin (𝟙 Y) := by
  have w := S.evaluate_simple k lin ((S.planar.dual f).right (𝟙 f))
  refine (congrArg (scalar k G.unit) (c.front_right (𝟙 f))).trans (w.trans ?_)
  change scalar k Y ((S.planar.dual (𝟙 Y)).left _) * _ = _
  rw [(S.compatible.identity Y).left, Ambi.identity_left]
  rfl

/-- The edge transformation factor of DR Lemma 4.1.5. Replacing
an edge label by an equivalent one scales the object dimension by
the square of the right planar dimension of the equivalence. -/
theorem dim_equivalence_scale [SimpleObject Y] (e : Bicategory.Equivalence X Y) :
    S.dim k lin (𝟙 X) = S.planar.rightDim k e.hom ^ 2 * S.dim k lin (𝟙 Y) := by
  apply mul_right_cancel₀ (show S.dim k lin (𝟙 Y) ≠ 0 from S.F_ne_zero k lin Y)
  rw [← c.dim_equivalence_sq k lin e, c.dim_rightDim k lin e.hom, mul_pow,
    sq (S.dim k lin (𝟙 Y)), mul_assoc]

/-- For a fixed ordinary equivalence of simple objects it is the
dimension of the connecting strand that detects pivotal compatibility. -/
theorem pivotal_iff_dim_eq [SimpleObject X] [SimpleObject Y] (e : Bicategory.Equivalence X Y) :
    (S.planar.dual e.hom).IsPivotalEquivalence ↔ S.dim k lin e.hom = S.dim k lin (𝟙 X) := by
  have w := S.evaluate_left k lin (𝟙 e.hom)
  constructor
  · intro h
    rw [h.left_id] at w
    exact w
  intro h
  have a : S.dim k lin e.hom = S.dim k lin (𝟙 Y) := by
    apply mul_left_cancel₀ (show S.dim k lin (𝟙 X) ≠ 0 from S.F_ne_zero k lin X)
    rw [← c.dim_equivalence_sq k lin e, ← h, sq]
  have hl : (S.planar.dual e.hom).left (𝟙 e.hom) = 𝟙 (𝟙 X) :=
    S.F_injective k lin X (w.symm.trans h)
  have hr : (S.planar.dual e.hom).right (𝟙 e.hom) = 𝟙 (𝟙 Y) :=
    S.F_injective k lin Y ((c.front_cut k lin (𝟙 e.hom)).symm.trans (w.symm.trans a))
  exact Ambi.pivotal_of_traces e _ hl hr

include lin in
/-- The planar factor is one exactly for pivotal adjoint equivalences. -/
theorem pivotal_iff_rightDim_one [SimpleObject X] [SimpleObject Y]
    (e : Bicategory.Equivalence X Y) :
    (S.planar.dual e.hom).IsPivotalEquivalence ↔ S.planar.rightDim k e.hom = 1 := by
  rw [c.pivotal_iff_dim_eq k lin e, c.dim_equivalence_scale k lin e,
    c.dim_rightDim k lin e.hom]
  have h : S.planar.rightDim k e.hom ≠ 0 :=
    left_ne_zero_of_mul_eq_one (Planar.rightDim_equivalence_mul_inv k S.compatible e)
  constructor
  · intro w
    have p := mul_right_cancel₀ (show S.dim k lin (𝟙 Y) ≠ 0 from S.F_ne_zero k lin Y) w
    rw [sq] at p
    exact (mul_left_cancel₀ h (p.symm.trans (mul_one _).symm))
  · intro w
    rw [w, one_pow]

end Surface.Circular
end CatLib.TwoCategory.StateSum
