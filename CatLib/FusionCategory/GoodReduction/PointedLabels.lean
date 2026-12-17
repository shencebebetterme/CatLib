/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:16:26 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.PointedSlots
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.FusionCategory.FusionMultiplicity.Products
public import CatLib.Models.GradedVec.LineDecomposition
public import CatLib.Models.GradedVec.Twist.LineVertex

/-! # Recovering the channel labels from an equivalence to a pointed model

Only the special fiber is used to identify the unique channel of
each product. This identification is independent of any lifting of
the tensor equivalence itself.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.PointedSlots
open CategoryTheory MonoidalCategory TwistedGradedVec GradedVec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I M G k : Type} [DecidableEq I] [DecidableEq M] [Fintype I] [Fintype M]
    [Group G] [Field k] {N : Rules I M} {A : N.Recoupling k}
    {ω : G → G → G → kˣ} {hω : IsAssociatorCocycle ω}
    (e : A.Space ≌ TwistedGradedVec ω hω)

local notation "L" => basicLine hω

def degree : G ≃ I :=
  let x : G ≃ SimpleClass (TwistedGradedVec ω hω) := simpleClassEquiv k
  let y : I ≃ SimpleClass A.Space := simpleClassEquiv k
  x.trans ((SimpleClass.equivOfEquivalence e.symm).trans y.symm)

def degreeIso (a : G) : e.functor.obj (line k (degree e a)) ≅ L a := by
  let x : G ≃ SimpleClass (TwistedGradedVec ω hω) := simpleClassEquiv k
  let y : I ≃ SimpleClass A.Space := simpleClassEquiv k
  have : Simple (L a) := simple_line k a
  let j := SimpleClass.mapEquivalence e.inverse (x a)
  have eq : j = y (degree e a) := (y.apply_symm_apply j).symm
  let i : e.inverse.obj (L a) ≅ line k (degree e a) :=
    (e.inverse.mapIso (SimpleClass.repOfIso (L a))).symm ≪≫
      (SimpleClass.mapRepIso e.inverse (x a)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep eq) ≪≫ SimpleClass.repOfIso (line k (degree e a))
  exact e.functor.mapIso i.symm ≪≫ e.counitIso.app _

theorem line_multiplicity [DecidableEq G] (a b c : G) :
    fusionMultiplicity k (L a) (L b) (L c) = if a*b = c then 1 else 0 := by
  let i : L a ⊗ L b ≅ L (a*b) := lineTensorIso k a b
  exact (Linear.homCongr k (Iso.refl (L c)) i).finrank_eq.trans
    ((fromLineLinearEquiv (line k (a*b)) c).finrank_eq.trans (line_finrank k _ _))

variable [e.functor.Monoidal] [e.functor.Linear k]

theorem slot_count [DecidableEq G] (a b c : G) :
    Fintype.card {i : M // N.allows (degree e a) (degree e b) (degree e c) i} =
      if a*b = c then 1 else 0 := by
  let := e.functor.additive_of_preserves_binary_products
  let X (g : G) : A.Space := line k (degree e g)
  rw [← N.line_multiplicity (k := k)]
  exact (fusionMultiplicity_map k e.functor (X a) (X b) (X c)).symm.trans
    ((fusionMultiplicity_congr k (degreeIso e a) (degreeIso e b) (degreeIso e c)).trans
      (line_multiplicity (hω := hω) a b c))

def ofEquivalence : PointedSlots N G := by
  classical
  have h (a b : G) := Fintype.card_eq_one_iff.mp ((slot_count e a b (a*b)).trans (ite_eq_left rfl))
  refine ⟨degree e, fun a b => (h a b).choose.val, ?_⟩
  intro a b t i
  obtain ⟨c,rfl⟩ := (degree e).surjective t
  constructor
  · intro hi
    by_cases hc : a*b = c
    · subst c
      exact ⟨rfl,congrArg Subtype.val ((h a b).choose_spec ⟨i,hi⟩)⟩
    · have empty := Fintype.card_eq_zero_iff.mp ((slot_count e a b c).trans (ite_eq_right hc))
      exact (empty.false ⟨i,hi⟩).elim
  · rintro ⟨hc,rfl⟩
    rw [hc]
    exact (h a b).choose.property

end CatLib.FusionMultiplicity.Rules.PointedSlots
