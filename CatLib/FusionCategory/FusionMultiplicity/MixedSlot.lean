/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:59:48 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.LabelTransport

/-! # Mixed associator entries on absorbing lines

Suppose a ⊗ X and X ⊗ b are both the simple X. The associator on
(a, X, b) is then a single scalar independent of the two vertices,
even for fusion tables with higher multiplicities elsewhere.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory CatLib.Recoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

universe z
variable {I J k : Type z} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field k]
    {M T : Type} [Fintype M] [DecidableEq M] [Fintype T] [DecidableEq T]
    {N : Rules I M} {P : Rules J T}

/-- The product has exactly one valid slot. -/
def SingleSlot (N : Rules I M) (a b c : I) (m : M) : Prop :=
  ∀ d t, N.allows a b d t ↔ d = c ∧ t = m

variable {a b c x : I} {m n : M}

omit [Fintype I] [Fintype M] in
theorem SingleSlot.allows (h : N.SingleSlot a b c m) : N.allows a b c m :=
  (h c m).mpr ⟨rfl,rfl⟩

omit [Fintype I] in
theorem SingleSlot.card (h : N.SingleSlot a b c m) :
    Fintype.card {t : M // N.allows a b c t} = 1 := by
  rw [Fintype.card_eq_one_iff]
  refine ⟨⟨m,h.allows⟩,fun r => Subtype.ext ?_⟩
  exact ((h c r).mp r.property).2

namespace Recoupling
variable (A : N.Recoupling k) {B : P.Recoupling k}

theorem mixed_slot (ha : N.SingleSlot a x x m) (hb : N.SingleSlot x b x n) :
    A.slotVertex x b x n ≫ A.slotVertex a x x m ▷ A.simpleLine b ≫
      (α_ (A.simpleLine a) (A.simpleLine x) (A.simpleLine b)).hom =
      A.F a x b x (x,m,n) (x,n,m) •
        (A.slotVertex a x x m ≫ A.simpleLine a ◁ A.slotVertex x b x n) := by
  rw [slotVertex_assoc,Finset.sum_eq_single (x,n,m)]
  · rintro ⟨d,r,t⟩ _ ne
    have z : A.F a x b x (x,m,n) (d,r,t) = 0 := by
      by_contra h
      have h' := (A.supportF _ _ _ _ _ _ h).2
      change (_ && _) = true at h'
      obtain ⟨p,q⟩ := Bool.and_eq_true _ _ |>.mp h'
      obtain ⟨rfl,rfl⟩ := (hb d r).mp p
      exact ne (by rw [show t = m from ((ha _ _).mp q).2])
    rw [z,zero_smul]
  · simp

theorem mixed_tree_ne_zero (ha : N.SingleSlot a x x m) (hb : N.SingleSlot x b x n) :
    A.slotVertex a x x m ≫ A.simpleLine a ◁ A.slotVertex x b x n ≠ 0 := by
  let p : A.simpleLine x ⊗ A.simpleLine b ⟶ A.simpleLine x := N.slotProjection k x b x n
  have hp : A.slotVertex x b x n ≫ p = 𝟙 _ := N.slotVertex_projection k _ _ _ _ hb.allows
  intro z
  have h := congrArg (fun f => f ≫ A.simpleLine a ◁ p) z
  rw [Category.assoc,← whiskerLeft_comp,hp,whiskerLeft_id,Category.comp_id,Limits.zero_comp] at h
  exact N.slotVertex_ne_zero k _ _ _ _ ha.allows h

variable {A}
theorem mixed_slot_eq (e : A.Space ≌ B.Space) [e.functor.Monoidal] [e.functor.Linear k]
    {u v y : J} {r t : T}
    (i : e.functor.obj (A.simpleLine a) ≅ B.simpleLine u)
    (j : e.functor.obj (A.simpleLine x) ≅ B.simpleLine y)
    (l : e.functor.obj (A.simpleLine b) ≅ B.simpleLine v)
    (ha : N.SingleSlot a x x m) (hb : N.SingleSlot x b x n)
    (hu : P.SingleSlot u y y r) (hv : P.SingleSlot y v y t) :
    A.F a x b x (x,m,n) (x,n,m) = B.F u y v y (y,r,t) (y,t,r) := by
  let := e.functor.additive_of_preserves_binary_products
  obtain ⟨p,hp⟩ := slot_scalar e i j j m r ha.allows hu.allows hu.card
  obtain ⟨q,hq⟩ := slot_scalar e j l j n t hb.allows hv.allows hv.card
  have h := congrArg (mapTree e.functor i j l j) (A.mixed_slot ha hb)
  have scale (z : k) (f : A.simpleLine x ⟶ A.simpleLine a ⊗ A.simpleLine x ⊗ A.simpleLine b) :
      mapTree e.functor i j l j (z • f) = z • mapTree e.functor i j l j f := by
    simp only [mapTree,Functor.map_smul,Linear.smul_comp,Linear.comp_smul]
  rw [mapTree_left e.functor i j l j j,scale,mapTree_right e.functor i j l j j,hp,hq] at h
  simp only [MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp,Linear.comp_smul,B.mixed_slot hu hv,smul_smul] at h
  have s := (smul_left_injective k (B.mixed_tree_ne_zero hu hv)) h
  apply mul_left_cancel₀ p.ne_zero
  apply mul_left_cancel₀ q.ne_zero
  simpa only [mul_assoc,mul_comm,mul_left_comm] using s.symm

end Recoupling
end CatLib.FusionMultiplicity.Rules
