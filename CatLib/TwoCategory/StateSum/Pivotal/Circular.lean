/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:01:35 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Caps

/-! # Circular traces and the ratio of sphere evaluations

The circular trace identity (Douglas–Reutter, Proposition 2.2.9) identifies
two cuts of each oriented sphere. It does not compare opposite orientations.
We use it to compare the two planar traces at a simple object and to show
that the ratio of sphere values is constant along nonzero 1-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B} {X Y : B}
    {f : X ⟶ Y}

omit [Strict B] in
@[simp] theorem Ambi.identity_right (u : 𝟙 X ⟶ 𝟙 X) : (Ambi.identity X).right u = u := by
  simp only [Ambi.right, Ambi.identity, Bicategory.Adjunction.id]
  rw [Bicategory.id_whiskerLeft, Bicategory.unitors_equal]
  simp

namespace Surface
variable (S : Surface G)

/-- Cutting a sphere at the source or the target gives the same result
in each orientation, the two separate rows of Chen (1). -/
structure Circular : Prop where
  front_eq {X Y : B} {f : X ⟶ Y} (u : f ⟶ f) : S.front u = S.frontCap u
  back_eq {X Y : B} {f : X ⟶ Y} (u : f ⟶ f) : S.back u = S.backCap u

/-- Nest right planar traces under a back cap. -/
theorem backCap_iterated (u : f ⟶ f) :
    S.backCap u = S.backCap ((S.planar.dual f).right u) := by
  let F := rightTensor G (S.dual Y)
  let e := (S.positive Y).ev
  unfold backCap
  rw [(S.compatible.comp (F.map f) e).right, (S.compatible.comp (F.map (𝟙 Y)) e).right,
    Ambi.comp_right, Ambi.comp_right, (S.right _ f).right, (S.right _ (𝟙 Y)).right,
    Ambi.map_right, Ambi.map_right, (S.compatible.identity Y).right, Ambi.identity_right]

variable {S} (c : S.Circular)

/-- Agreement at the source and invariance under changing the cut together
identify the four closures of any coupon. -/
theorem Circular.fourClosures (e : S.Circular) (h : S.Spherical) : S.FourClosures := by
  intro X Y f u
  have a := S.spherical_iff.mp h u
  exact ⟨a, e.front_eq u, a.trans (e.back_eq u)⟩

theorem FourClosures.spherical (h : S.FourClosures) : S.Spherical :=
  fun _ u => (h u).1

theorem FourClosures.circular (h : S.FourClosures) : S.Circular where
  front_eq u := (h u).2.1
  back_eq u := (h u).1.symm.trans (h u).2.2

/-- The equality of the two orientations expressed using target caps. -/
theorem FourClosures.backCap_eq_frontCap (h : S.FourClosures) (u : f ⟶ f) :
    S.backCap u = S.frontCap u :=
  (h u).2.2.symm.trans (h u).2.1

include c in
theorem Circular.front_right (u : f ⟶ f) :
    S.front u = S.front ((S.planar.dual f).right u) := by
  rw [c.front_eq, S.cap_iterated, ← c.front_eq]

include c in
theorem Circular.back_right (u : f ⟶ f) :
    S.back u = S.back ((S.planar.dual f).right u) := by
  rw [c.back_eq, S.backCap_iterated, ← c.back_eq]

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
  [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]
  [SimpleObject G.unit] (lin : TensorLinear k G)

variable (S) in
/-- Linear cyclic trace of the back closure with no sphericality assumption. -/
def backTrace (X Y : B) : CyclicTrace k (X ⟶ Y) k := by
  let := lin.right_add
  let := lin.right_linear
  exact pullTrace (S.planar.trace k G.unit (G.obj Y (S.dual X)))
    ((rightTensor G (S.dual X)).mapFunctor X Y ⋙ precomp _ (S.negative X).coev)

variable (S)
/-- Front evaluation on `End(𝟙 X)`. -/
def F (X : B) := (S.trace k lin X X).tr (𝟙 X)

/-- Back evaluation on `End(𝟙 X)`. -/
def Bval (X : B) := (S.backTrace k lin X X).tr (𝟙 X)

/-- The quotient `b_X / f_X` of the back and front values of the identity. -/
def ratio (X : B) : k := S.Bval k lin X (𝟙 _) / S.F k lin X (𝟙 _)

theorem F_ne_zero (X : B) [SimpleObject X] : S.F k lin X (𝟙 _) ≠ 0 :=
  S.planar.sphere_ne_zero k lin (S.positive X)

/-- On a simple region any endomorphism of the identity strand is scalar,
so the two evaluations differ by a fixed factor. -/
theorem Bval_eq_ratio [SimpleObject X] (z : 𝟙 X ⟶ 𝟙 X) :
    S.Bval k lin X z = S.ratio k lin X * S.F k lin X z := by
  let := LocallyFiniteSemisimple.finite (k := k) X X
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k z
  rw [← ha, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm, ratio,
    div_mul_cancel₀ _ (S.F_ne_zero k lin X)]

theorem F_injective (X : B) [SimpleObject X] : Function.Injective (S.F k lin X) := by
  let := LocallyFiniteSemisimple.finite (k := k) X X
  intro a b e
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k a
  obtain ⟨s,hs⟩ := endomorphism_simple_eq_smul_id k b
  rw [← hr, ← hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  rw [← hr, ← hs, mul_right_cancel₀ (S.F_ne_zero k lin X) e]

variable {S}
include c in
theorem Circular.front_cut (u : f ⟶ f) :
    S.F k lin X ((S.planar.dual f).left u) = S.F k lin Y ((S.planar.dual f).right u) :=
  congrArg (scalar k G.unit) ((S.front_left u).symm.trans (c.front_right u))

include c in
theorem Circular.back_cut (u : f ⟶ f) :
    S.Bval k lin X ((S.planar.dual f).left u) = S.Bval k lin Y ((S.planar.dual f).right u) :=
  congrArg (scalar k G.unit) ((S.back_left u).symm.trans (c.back_right u))

include c k lin in
/-- At a simple object, cancelling the nonzero front sphere identifies
the left and right planar traces of every endomorphism of a loop. -/
theorem Circular.loop_trace [SimpleObject X] {g : X ⟶ X} (u : g ⟶ g) :
    (S.planar.dual g).left u = (S.planar.dual g).right u :=
  S.F_injective k lin X (c.front_cut k lin u)

include c in
/-- If the evaluations at `Y` are proportional, the same factor occurs
at any simple source of a nonzero strand into `Y`. -/
theorem Circular.ratio_of_map [SimpleObject X] (hf : ¬ Limits.IsZero f) {r : k}
    (h : ∀ z, S.Bval k lin Y z = r * S.F k lin Y z) : S.ratio k lin X = r := by
  obtain ⟨v,hv⟩ := (S.planar.dual f).exists_return k (𝟙 f)
    (mt (Limits.IsZero.iff_id_eq_zero f).mpr hf)
  have e := c.back_cut k lin (v ≫ 𝟙 f)
  rw [h, ← c.front_cut, hv, S.Bval_eq_ratio] at e
  exact mul_right_cancel₀ (S.F_ne_zero k lin X) e

include c in
/-- Invariance under linkage needs neither simplicity of the connecting
strand nor a choice of representatives. -/
theorem Circular.ratio_linked [SimpleObject X] [SimpleObject Y] (h : Linked X Y) :
    S.ratio k lin X = S.ratio k lin Y := by
  obtain ⟨_,hf⟩ := h
  exact c.ratio_of_map k lin hf (S.Bval_eq_ratio k lin)

end Surface
end CatLib.TwoCategory.StateSum
