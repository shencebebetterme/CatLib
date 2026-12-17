/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:26:16 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.BackRadical
public import CatLib.TwoCategory.StateSum.Pivotal.CircularWrinkle
public import CatLib.TwoCategory.StateSum.Pivotal.LoopRestriction
public import CatLib.TwoCategory.StateSum.Pivotal.ObjectMateFull
public import CatLib.TwoCategory.StateSum.Pivotal.SimpleFolds
public import CatLib.TwoCategory.StateSum.Pivotal.TurnTrace

/-! # Spherical restriction from a local turn of loops

For Chen's Lemma 2.1, only the two tensor translations at a dual pair
and the open ribbon calculation there are needed. The cap functor
detects a coupon on the identity by a nondegenerate trace pairing.
This works in a bicategory with weak unitors and associators, even when
the tensor unit is not simple.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {P : Planar B} {X D A I : B}

section Trace
variable (c : Compatible P) (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

include c in
/-- A right planar trace pairing has zero radical at any two endpoints.
Turn the two coupons around and use the left pairing at the reversed strands. -/
theorem Compatible.rightTrace_radical (f g : A ⟶ I) :
    (P.rightTrace k A I).radical f g = ⊥ := by
  apply eq_bot_iff.mpr
  intro u hu
  change u = 0
  let e := conjugateLinearEquiv k (P.dual g).out (P.dual f).out
  apply e.injective
  rw [map_zero]
  change P.mate u ∈ (⊥ : Submodule k ((P.dual g).star ⟶ (P.dual f).star))
  rw [← P.leftTrace_radical k]
  intro w
  obtain ⟨v,rfl⟩ := (conjugateEquiv (P.dual f).out (P.dual g).out).surjective w
  change (P.dual (P.dual g).star).left (P.mate u ≫ P.mate v) = 0
  rw [← P.mate_comp, c.rotate, P.cyclic_right]
  exact hu v

variable [IsAlgClosed k]

include c k in
/-- At a simple strand, the right trace distinguishes endomorphisms.
No simplicity of either endpoint is necessary. -/
theorem Compatible.right_injective (f : A ⟶ I) [Simple f] :
    Function.Injective (P.dual f).right := by
  let := LocallyFiniteSemisimple.finite (k := k) A I
  have nz := trace_id_ne_zero _ f (c.rightTrace_radical k f f)
  intro u v h
  change (P.rightTrace k A I).tr f u = (P.rightTrace k A I).tr f v at h
  obtain ⟨r,hr⟩ := endomorphism_simple_eq_smul_id k u
  obtain ⟨s,hs⟩ := endomorphism_simple_eq_smul_id k v
  rw [← hr, ← hs, map_smul, map_smul] at h
  rw [← hr, ← hs, (smul_left_injective k nz) h]

end Trace

namespace LoopTurn

/-- The right trace of an endomorphism after applying a functor to strands. -/
def evaluate (P : Planar B) {C : Type*} [Category* C] (F : C ⥤ (A ⟶ I))
    {f : C} (u : f ⟶ f) :=
  (P.dual (F.obj f)).right (F.map u)

variable (P) {C : Type*} [Category* C] {F G : C ⥤ (A ⟶ I)}

/-- A natural change of presentation of the cap preserves its value. -/
theorem evaluate_natIso (i : F ≅ G) {f : C} (u : f ⟶ f) :
    evaluate P F u = evaluate P G u := by
  have h := P.cyclic_right (i.inv.app f) (F.map u ≫ i.hom.app f)
  rw [i.hom.naturality, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp,
    ← i.hom.naturality, Category.assoc, Iso.hom_inv_id_app, Category.comp_id] at h
  exact h.symm

/-- A conjugate coupon has the same cap value. -/
theorem evaluate_conj (F : C ⥤ (A ⟶ I)) {f g : C} (i : f ≅ g) (u : f ⟶ f) :
    evaluate P F (i.inv ≫ u ≫ i.hom) = evaluate P F u := by
  unfold evaluate
  rw [Functor.map_comp, P.cyclic_right, ← Functor.map_comp, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- Tensor a loop with the other sheet, then close it with the evaluation.
The equality `p` names the common endpoint of two tensor translations. -/
def cap (R : B ⥤ᵖ B) (X : B) (p : R.obj X = A) (e : A ⟶ I) :
    (X ⟶ X) ⥤ (A ⟶ I) :=
  (p ▸ R.mapFunctor X X : (X ⟶ X) ⥤ (A ⟶ A)) ⋙ postcomp _ e

variable {P} {R L : B ⥤ᵖ B}

/-- Close the loop before the cap. This is the target version of iterated closure. -/
theorem evaluate_iterated (c : Compatible P) (s : Preserves P R)
    (p : R.obj X = A) (e : A ⟶ I) {f : X ⟶ X} (u : f ⟶ f) :
    evaluate P (cap R X p e) u =
      evaluate P (cap R X p e) ((P.dual f).right u) := by
  subst A
  change (P.dual (R.map f ≫ e)).right (R.map₂ u ▷ e) =
    (P.dual (R.map (𝟙 X) ≫ e)).right (R.map₂ ((P.dual f).right u) ▷ e)
  rw [(c.comp (R.map f) e).right, (c.comp (R.map (𝟙 X)) e).right,
    Ambi.comp_right, Ambi.comp_right, (s f).right, (s (𝟙 X)).right,
    Ambi.map_right, Ambi.map_right, (c.identity X).right, Ambi.identity_right]

end LoopTurn

/-- Data at a single dual pair. The mate reverses the product of a loop
with its adjoint. Its comparison is natural in the loop coupon. Sliding
through the cap and cancelling the open twists are equations of open diagrams. -/
structure LoopTurn (P : Planar B) (R L : B ⥤ᵖ B) (X D : B)
    (p : L.obj D = R.obj X) (e : R.obj X ⟶ I) where
  mate : (X ⟶ X) ⥤ (D ⟶ D)
  unit : mate.obj (𝟙 X) ≅ 𝟙 D
  pair (f : X ⟶ X) : mate.obj (f ≫ (P.dual f).star) ≅ mate.obj (P.dual f).star ≫ mate.obj f
  natural {f : X ⟶ X} (u : f ⟶ f) :
    mate.map (u ▷ (P.dual f).star) ≫ (pair f).hom =
      (pair f).hom ≫ mate.obj (P.dual f).star ◁ mate.map u
  slide : mate ⋙ LoopTurn.cap L D p e ≅ LoopTurn.cap R X rfl e
  cancel (f : X ⟶ X) :
    let b := P.dual (mate.obj f)
    b.over ((P.dual f).turnCup mate unit (pair f)) ≫
      b.under ((P.dual f).turnCap mate unit (pair f)) = 𝟙 b.star

namespace LoopTurn

variable {R L : B ⥤ᵖ B} {p : L.obj D = R.obj X} {e : R.obj X ⟶ I}
    (t : LoopTurn P R L X D p e) (c : Compatible P)
    (sR : Preserves P R) (sL : Preserves P L)
include t c sR sL

/-- Changing the side of a planar trace gives the same evaluation on
the cap. This step is independent of linearity and finiteness. -/
theorem cut {f : X ⟶ X} (u : f ⟶ f) :
    evaluate P (cap R X rfl e) ((P.dual f).left u) =
      evaluate P (cap R X rfl e) ((P.dual f).right u) := by
  have turn := (P.dual f).turn_trace_of_cancel t.mate t.unit (t.pair f)
    (P.dual (t.mate.obj f)) (t.cancel f) u (t.mate.map u) (t.natural u)
  rw [← evaluate_iterated c sR rfl e u, ← evaluate_natIso P t.slide, ← evaluate_natIso P t.slide]
  change evaluate P (cap L D p e) (t.mate.map ((P.dual f).left u)) =
    evaluate P (cap L D p e) (t.mate.map u)
  rw [evaluate_iterated c sL p e (t.mate.map u), turn, evaluate_conj]

variable (k : Type*) [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject X]

include k in
/-- At a simple object, bending the identity strand to a cap identifies
left and right traces. The tensor unit need not be simple. -/
theorem loop_trace (b : (cap R X rfl e).IsEquivalence)
    {f : X ⟶ X} (u : f ⟶ f) : (P.dual f).left u = (P.dual f).right u := by
  let H := cap R X rfl e
  let := simple_obj H (𝟙 X)
  apply H.map_injective
  exact c.right_injective k (H.obj (𝟙 X)) (t.cut c sR sL u)

include k in
/-- Any full tensor category inside these loops inherits a spherical pivot. -/
theorem restrict_spherical (b : (cap R X rfl e).IsEquivalence)
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (F : C ⥤ EndMonoidal X) [F.Monoidal] [F.Full] [F.Faithful] :
    (c.restrict F).IsTraceSpherical := by
  let := P.hasAdjoints
  let := endRigid X
  have h : (c.loopPivotal X).IsTraceSpherical :=
    c.loopPivotal_trace_iff.mpr (fun _ u => t.loop_trace c sR sL k b u)
  exact h.restrict F

end LoopTurn

namespace Surface.TwistCancellation
open Gray
variable [Strict B] {G : MonoidStructure B} {S : Surface G}

/-- Specialize to a Gray monoid using just cancellation of the open twists. -/
def loopTurn (t : S.TwistCancellation) (X : B) :
    LoopTurn S.planar (rightTensor G (S.dual X)) (leftTensor G X) X
      (S.dual X) rfl (S.positive X).ev where
  mate := S.sharp X X
  unit := objectMate_id (S.positive X)
  pair f := objectMate_comp (S.positive X) (S.positive X) (S.positive X)
    f (S.planar.dual f).star
  natural u := objectMate_comp_left _ _ _ u _
  slide := objectMate_ev _ _
  cancel f := t f

variable (t : S.TwistCancellation) (k : Type*) [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [LocallyFiniteSemisimple k B] (lin : TensorLinear k G)

include t k lin in
/-- Even for a nonsimple unit, the ribbon calculation at a simple object
allows restriction to any full tensor subcategory of loops. -/
theorem restrict_spherical [SimpleObject X]
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (F : C ⥤ EndMonoidal X) [F.Monoidal] [F.Full] [F.Faithful] :
    (S.compatible.restrict F).IsTraceSpherical :=
  (t.loopTurn X).restrict_spherical S.compatible (S.right _) (S.left _) k
    (rightCap_isEquivalence k lin (S.positive X) X) F

include t k lin in
/-- The object carrying the loops may be specified in any biequivalent
bicategory. Only simplicity of this object is used. -/
theorem spherical_of_biequivalence {A : Type*} [Bicategory A]
    [∀ X Y : A, Abelian (X ⟶ Y)] {Y : A} [SimpleObject Y]
    {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (e : Biequivalence A B) (F : C ⥤ EndMonoidal Y)
    [F.Monoidal] [F.Full] [F.Faithful] : AdmitsSphericalStructure C := by
  let : (onEnd e.functor Y).IsEquivalence := e.isBiequivalence.onHom Y Y
  let : SimpleObject (e.functor.obj Y) := (e.simpleObject_iff Y).mp inferInstance
  exact ⟨_, (t.restrict_spherical k lin (F ⋙ onEnd e.functor Y)).isSpherical⟩

end Surface.TwistCancellation
end CatLib.TwoCategory.StateSum
