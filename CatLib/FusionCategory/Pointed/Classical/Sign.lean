/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:16:20 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.Classical.Bound

/-! # The involution test with a conjugation-invariant sign -/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.Total
open CategoryTheory TwistedGradedVec SubgroupDatum DoubleTriple FusionCenter
open scoped IsMulCommutative Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
  FusionCategory.center braidedFusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]

theorem sign_bound (H : Subgroup G) [H.Normal] [IsMulCommutative H]
    (s : RepCopy ((diagonal kˣ H).subcategory (trivialTwist k G)))
    (sq : ∀ g : G, g*g ∈ H)
    (p : G → Prop) (one : p 1)
    (mul : ∀ a ∈ H, ∀ b ∈ H, p (a*b) ↔ (p a ↔ p b))
    (inv : ∀ g a : G, p (rightConjugation g a) ↔ p a)
    (nontriv : ∃ a ∈ H, ¬p a) :
    H.index * 2 ≤ Nat.card {g : G // g*g=1} := by
  let I := (G ⧸ H) × Bool
  let x (i : I) : G := Quotient.out i.1
  let χ (i : I) (a : G) : kˣ := if i.2 = true ∧ ¬p a then -1 else 1
  have q (i : I) : QuotientGroup.mk' H (x i) = i.1 := Quotient.out_eq _
  have t (i : I) : i.1 * i.1 = 1 := by
    rw [← q i,← map_mul]
    exact QuotientGroup.eq_one_iff _ |>.mpr (sq _)
  rw [Subgroup.index_eq_card,show 2 = Nat.card Bool from by simp,← Nat.card_prod]
  refine involution_bound H s x χ (fun i => by simp [χ,one]) ?_ (fun _ => sq _) ?_ ?_ ?_
  · intro i a ha b hb
    by_cases u : i.2 = true <;> by_cases v : p a <;> by_cases w : p b <;>
      simp [χ,mul a ha b hb,u,v,w]
  · intro i a ha
    simp only [χ,inv]
    split <;> simp
  · intro i j hij
    have e : i.1 * j.1 = 1 := by
      rw [← q i,← q j,← map_mul]
      exact QuotientGroup.eq_one_iff _ |>.mpr hij
    have same : i.1 = j.1 := mul_left_cancel ((t i).trans e.symm)
    exact congrArg Quotient.out same
  · intro i j eq f
    apply Prod.ext
    · rw [← q i,eq,q]
    · obtain ⟨a,ha,u⟩ := nontriv
      have z := congrArg Units.val (f a ha)
      cases v : i.2 <;> cases w : j.2 <;> first | rfl | norm_num [χ,v,w,u] at z

end CatLib.GradedVec.Total