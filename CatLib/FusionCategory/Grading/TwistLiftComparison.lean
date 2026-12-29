/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:55:47 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TwistComparison

public import CatLib.FusionCategory.Grading.TwistCrossings
public import CatLib.FusionCategory.Grading.TwistMarkingTensor
public import CatLib.FusionCategory.Grading.TwistSquares

/-! # The rescaled comparison preserves the marked lift -/
@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G H : Type u} [Field k] [IsAlgClosed k] [Group G] [Group H]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k H C} {Q : PicardMultiplication k G C}

variable {a : P.CoherentReassociation} {b : Q.CoherentReassociation}
    (e : H ≃* G) (p : a.piecesSystem.Comparison (b.piecesSystem.reindex e))
    {z : G → G → G → kˣ} (hz : IsAssociatorCocycle z)
local notation "F" => p.equiv.functor
local notation "A" => CoherentReassociation.twist a (hz.comap e.toMonoidHom)
local notation "B" => CoherentReassociation.twist b hz
variable (n : IsNormalizedAssociator z) (i : a.marking ⋙ p.equiv.functor ≅ b.marking)
local notation "q" => twistComparison e p hz
local notation "U" => CoherentReassociation.markChange a (A)
local notation "V" => CoherentReassociation.markChange b (B)

/-- Conjugate the square of marked objects by the two comparisons of units. -/
def twistIso (i : a.marking ⋙ (F) ≅ b.marking) :
    (A).marking ⋙ (q).equiv.functor ≅ (B).marking := by
  let j := Functor.isoWhiskerRight (U).symm F ≪≫ i ≪≫ (V)
  exact j

local notation "j" => twistIso e p hz i

theorem twistIso_app (T : C) :
    (F).map ((U).app T).hom ≫ (j).hom.app T = i.hom.app T ≫ ((V).app T).hom := by
  exact ((F).mapIso ((U).app T)).hom_inv_id_assoc (i.hom.app T ≫ ((V).app T).hom)

include n in
theorem twistIso_monoidal [i.hom.IsMonoidal] : (j).hom.IsMonoidal := by
  apply isMonoidal_of_tensor
  intro X Y
  rw [comp_μ,Category.assoc]
  have m := NatTrans.IsMonoidal.tensor (τ := i.hom) X Y
  rw [comp_μ,Category.assoc] at m
  exact tensor_marking_change F
    (twistIso_app e p hz i X) (twistIso_app e p hz i Y) (twistIso_app e p hz i (X ⊗ Y))
    (a.markChange_tensor (A) (a.twist_agree _ (n.comap e.toMonoidHom)) X Y)
    (b.markChange_tensor (B) (b.twist_agree _ n) X Y) m

variable {s : P.NeutralCharge} {t : Q.NeutralCharge}

include n in
theorem twistIso_half (h : PreservesHalfBraiding F i (a.half s) (b.half t)) :
    PreservesHalfBraiding (q).equiv.functor (j) ((A).half s) ((B).half t) := by
  intro T m
  have w := h T m
  rw [← Category.assoc ((F).map _),← Category.assoc] at w
  rw [← Category.assoc ((q).equiv.functor.map _),← Category.assoc]
  exact half_marking_change F (m := m) (twistIso_app e p hz i T)
    (a.markChange_half (A) (a.twist_agree _ (n.comap e.toMonoidHom)) s T m)
    (b.markChange_half (B) (b.twist_agree _ n) t T ((F).obj m)) w

variable {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
local notation "R" => Discrete.monoidalFunctor e.toMonoidHom ⋙ D
local notation "act" g:max => Functor.obj (BraidedAut.action (R)) (Discrete.mk g)

include n in
theorem twistIso_lift {x : s.Twist (R)} {y : t.Twist D}
    (h : p.PreservesLift i (a.passages x) (HomogeneousSystem.Passages.reindex
      (S := b.piecesSystem) (J := b.marking) (L := D) (b.passages y) e)) :
    (q).PreservesLift (j) ((A).passages x) (HomogeneousSystem.Passages.reindex
      (S := (B).piecesSystem) (J := (B).marking) (L := D) ((B).passages y) e) := by
  intro g m d T
  have w : ((F).obj m).degree = e g := e.symm_apply_eq.mp ((p.degree m).trans d)
  exact passage_marking_change F (m := m)
    (twistIso_app e p hz i T) (twistIso_app e p hz i ((act g).obj T))
    (a.markChange_passages (A) (a.twist_agree _ (n.comap e.toMonoidHom)) x (x := m) d T)
    (b.markChange_passages (B) (b.twist_agree _ n) y (x := (F).obj m) w T)
    (h d T)

end CatLib.PicardMultiplication.CoherentReassociation
