/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:36:36 +08:00
-/
module

public import CatLib.GroupTheory.IsocategoricalPower
public import CatLib.GroupTheory.IsocategoricalOdd

/-! # Reducing the modified group law to a normal abelian 2-subgroup -/

@[expose] public section
noncomputable section
namespace CatLib.Isocategorical
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G]
namespace Datum
variable (D : Datum G)
local notation "W" => D.A →* ℂˣ
local notation "K" => G ⧸ D.A
variable [Finite G] (n : ℕ) (odd : Odd n) (hp : IsPGroup 2 (D.image n))
local notation "B" => D.reduced n odd hp
local notation "P" => D.power n

def quotient : (G ⧸ D.image n) →* (K) :=
  QuotientGroup.lift (D.image n) D.q (fun _ hx => (QuotientGroup.eq_one_iff _).mpr (D.image_le n hx))

theorem dual_action (x : G ⧸ D.image n) (χ : (B).A →* ℂˣ) :
    ((B).act x χ).comp (P) = D.act (D.quotient n x) (χ.comp (P)) := by
  induction x using QuotientGroup.induction_on with
  | _ x =>
    apply MonoidHom.ext
    intro a
    obtain ⟨c,rfl⟩ := (D.action (D.q x)).surjective a
    change (B).act ((B).q x) χ (P (MulAut.conjNormal x c)) =
      D.act (D.q x) (χ.comp (P)) (D.action (D.q x) c)
    rw [power_conj,act_apply]
    exact (B).act_apply ((B).q x) χ (P c)

namespace System
variable {D} (S : D.System)

def reduce : (B).System where
  j := MonoidHom.mk' (fun χ => (S.j (χ.comp (P))).comp
    (MonoidHom.mk' (fun ψ : (B).A →* ℂˣ => ψ.comp (P)) (by intros; rfl))) (by
      intro χ ψ
      apply MonoidHom.ext
      intro ρ
      change S.j (χ.comp (P) * ψ.comp (P)) (ρ.comp (P)) = _
      rw [map_mul]
      rfl)
  skew χ ψ := S.skew (χ.comp (P)) (ψ.comp (P))
  u x χ := S.u (D.quotient n x) (χ.comp (P))
  unit χ := by rw [map_one,S.unit]
  law x χ ψ := by
    change S.u (D.quotient n x) (χ.comp (P) * ψ.comp (P)) / _ =
      S.j (((B).act x χ).comp (P)) (((B).act x ψ).comp (P)) /
      S.j (χ.comp (P)) (ψ.comp (P))
    rw [dual_action,dual_action,S.law]

theorem reduce_correction (x y : G ⧸ D.image n) :
    (S.reduce n odd hp).correction x y =
      P (S.correction (D.quotient n x) (D.quotient n y)) := by
  apply character_ext (B) (x*y)
  intro χ
  rw [correction_spec]
  change S.u (D.quotient n x) (((B).act y χ).comp (P)) *
      S.u (D.quotient n y) (χ.comp (P)) / S.u (D.quotient n (x*y)) (χ.comp (P)) =
    (((B).act (x*y) χ).comp (P)) _
  rw [dual_action,dual_action,map_mul,correction_spec]

/-- The two modified multiplication laws agree under the identity on labels. -/
def reduction : (S.raised n odd).Twist ≃* (S.reduce n odd hp).Twist where
  toEquiv := (S.raised n odd).label.trans (S.reduce n odd hp).label.symm
  map_mul' x y := by
    apply (S.reduce n odd hp).label.injective
    change (S.raised n odd).label (x*y) =
      (S.reduce n odd hp).label ((S.reduce n odd hp).label.symm ((S.raised n odd).label x) *
        (S.reduce n odd hp).label.symm ((S.raised n odd).label y))
    rw [label_mul,label_mul,Equiv.apply_symm_apply,Equiv.apply_symm_apply,raised_correction,
      reduce_correction,power_val,Subgroup.coe_pow]
    rfl

end System
end Datum
end CatLib.Isocategorical
