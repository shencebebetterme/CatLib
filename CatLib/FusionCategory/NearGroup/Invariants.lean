/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:21:01 +08:00
-/
module

public import CatLib.FusionCategory.NearGroup.Blocks
public import CatLib.FusionCategory.FusionMultiplicity.MixedSlot
public import CatLib.TensorCategory.Pivotal.SelfPairingTrace

/-! # Tensor invariants of near-group recouplings

A tensor equivalence identifies the distinguished simple, matches the
lines by an additive equivalence and preserves the mixed coefficients.
The distinguished simple has two distinct channels in its square,
even when the multiplicity of its own channel is only one.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.NearGroup
open CategoryTheory MonoidalCategory Rules.Recoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 780000

variable {I J M L G H k : Type} [Field k] [AddCommGroup G] [AddCommGroup H]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Fintype M] [Fintype L] [DecidableEq M] [DecidableEq L]
    {N : Rules I M} {P : Rules J L} (S : NearGroup N G) (T : NearGroup P H)
    {A : N.Recoupling k} {B : P.Recoupling k}
    (E : A.Space ≌ B.Space) [E.functor.Monoidal] [E.functor.Linear k]

include E
private theorem slot_image {a b c : I} {i : M} (h : N.allows a b c i) :
    ∃ j, P.allows (labelMap E a) (labelMap E b) (labelMap E c) j := by
  have p := Fintype.card_pos_iff.mpr (show Nonempty {i // N.allows a b c i} from ⟨⟨i,h⟩⟩)
  rw [← slots_labelMap E a b c] at p
  obtain ⟨⟨j, hj⟩⟩ := Fintype.card_pos_iff.mp p
  exact ⟨j, hj⟩

theorem label_star : labelMap E S.star = T.star := by
  rcases T.cover (labelMap E S.star) with h | ⟨g,h⟩
  · exact h
  obtain ⟨i,hi⟩ := slot_image E (S.xxx N.unitSlot)
  obtain ⟨j,hj⟩ := slot_image E ((S.xxg 0 N.unitSlot).mpr rfl)
  rw [h] at hi hj
  apply False.elim
  apply S.star_ne 0
  apply (labelMap E).injective
  exact h.trans (((T.gg _ _ _ _).mp hi).1.trans ((T.gg _ _ _ _).mp hj).1.symm)

theorem label_equiv :
    ∃ α : G ≃+ H, ∀ g, labelMap E (S.line g) = T.line (α g) := by
  have image (g : G) : ∃ h, labelMap E (S.line g) = T.line h := by
    refine (T.cover _).resolve_left ?_
    rw [← S.label_star T E]
    exact (labelMap E).injective.ne (S.ne g)
  choose α hα using image
  have inj : Function.Injective α := fun a b eq =>
    S.inj ((labelMap E).injective ((hα a).trans ((congrArg T.line eq).trans (hα b).symm)))
  have surj : Function.Surjective α := by
    intro y
    obtain ⟨x, hx⟩ := (labelMap E).surjective (T.line y)
    rcases S.cover x with rfl | ⟨a, rfl⟩
    · rw [S.label_star T E] at hx
      exact (T.star_ne y hx).elim
    exact ⟨a, T.inj ((hα a).symm.trans hx)⟩
  have add (a b : G) : α (a+b) = α a + α b := by
    obtain ⟨j,hj⟩ := slot_image E ((S.gg a b _ N.unitSlot).mpr ⟨rfl,rfl⟩)
    rw [hα, hα, hα] at hj
    exact T.inj ((T.gg _ _ _ _).mp hj).1
  exact ⟨⟨Equiv.ofBijective α ⟨inj,surj⟩, add⟩, hα⟩

def starIso : E.functor.obj (A.simpleLine S.star) ≅ B.simpleLine T.star :=
  labelMapIso E S.star ≪≫ eqToIso (congrArg B.simpleLine (S.label_star T E))

theorem bicharacter_equiv :
    ∃ α : G ≃+ H, ∀ g h, S.gXg A g h = T.gXg B (α g) (α h) := by
  obtain ⟨α, hα⟩ := S.label_equiv T E
  have i (g : G) : E.functor.obj (A.simpleLine (S.line g)) ≅ B.simpleLine (T.line (α g)) :=
    labelMapIso E (S.line g) ≪≫ eqToIso (congrArg B.simpleLine (hα g))
  exact ⟨α, fun g h => mixed_slot_eq E (i g) (S.starIso T E) (i h)
    (S.gx g) (S.xg h) (T.gx _) (T.xg _)⟩

open FusionCenter

theorem star_trace [IsAlgClosed k] [RigidCategory A.Space] [RigidCategory B.Space]
    (p : ExactPairing (A.simpleLine S.star) (A.simpleLine S.star))
    (q : ExactPairing (B.simpleLine T.star) (B.simpleLine T.star)) :
    let := FusionCategory.ofExisting k A.Space
    let := FusionCategory.ofExisting k B.Space
    pairingTrace k p p = pairingTrace k q q := by
  let := FusionCategory.ofExisting k A.Space
  let := FusionCategory.ofExisting k B.Space
  let := E.functor.additive_of_preserves_binary_products
  let : Simple (B.simpleLine T.star) := GradedVec.simple_line k _
  obtain ⟨p',h⟩ := SelfPairing.transport_trace k E.functor p (S.starIso T E)
  exact h.trans (SelfPairing.trace_eq_of_iso k p' q (Iso.refl _))

end CatLib.FusionMultiplicity.NearGroup
