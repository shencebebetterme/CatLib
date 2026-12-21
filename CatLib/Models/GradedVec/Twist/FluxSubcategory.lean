/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:03:14 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.LagrangianSubcategories

/-! # Flux subgroups and intersections with the canonical Lagrangian -/

@[expose] public section
noncomputable section
namespace CatLib.DoubleTriple
open CategoryTheory MonoidalCategory FusionCenter TwistedGradedVec GradedVec
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center braidedFusionCenter
set_option maxHeartbeats 850000
variable {G k : Type} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
local notation "T" => TwistedGradedVec ω h
local notation "Z" => Center (TwistedGradedVec ω h)
set_option backward.isDefEq.respectTransparency false

/-- The triple imposing only a restriction on the support. -/
def fluxTriple (n : IsNormalizedAssociator ω) (H : Subgroup G) [H.Normal] : DoubleTriple ω where
  K := H
  H := ⊥
  B _ _ := 1
  normalK := inferInstance
  normalH := inferInstance
  commute := by
    intro a b _ hb
    rw [Subgroup.mem_bot.mp hb,mul_one,one_mul]
  outside := fun _ => rfl
  rows := {
    mul := by
      intro a b c _ hb hc
      rw [Subgroup.mem_bot.mp hb,Subgroup.mem_bot.mp hc]
      simp [doubleTheta,n.left,n.middle]
    invariant := by
      intro a b c d x _ hb _ eq
      rw [Subgroup.mem_bot.mp hb] at eq ⊢
      have hd : d = 1 := mul_left_cancel (eq.symm.trans (by simp))
      simp [hd,doubleTheta,n.left,n.middle,n.right] }
  columns := {
    mul := by
      intro a b c ha _ _
      rw [Subgroup.mem_bot.mp ha]
      simp [doubleTheta,rightConjugation,n.left,n.middle,n.right]
    invariant := by
      intro a b c d x ha _ _ _
      rw [Subgroup.mem_bot.mp ha]
      simp [doubleTheta,rightConjugation,n.left,n.middle,n.right] }

omit [Fintype G] in
theorem fluxTriple_iff (H : Subgroup G) [H.Normal] (X : Z) :
    (fluxTriple n H).objects h X ↔ ∀ a, HasFlux X a → a ∈ H := by
  refine ⟨fun hx a ha => (hx a ha).choose,fun hx a ha => ⟨hx a ha,?_⟩⟩
  intro b hb
  have e : b = 1 := Subgroup.mem_bot.mp hb
  subst b
  intro v
  change centralTransport X 1 _ v = ((1 : kˣ) : k) • v
  rw [Units.val_one,one_smul]
  exact (conjugationAction X).transport_one n a v

omit [Fintype G] in
include n in
theorem one_B (P : DoubleTriple ω) {b : G} (hb : b ∈ P.H) : P.B 1 b = 1 := by
  have t : (P.B 1 b)⁻¹ = 1 := P.swap.B_one n hb
  simpa using t

omit [Fintype G] in
theorem charge_iff (H : Subgroup G) [H.Normal] (X : Z) :
    (fluxTriple n H).swap.objects h X ↔ (∀ a, HasFlux X a → a = 1) ∧
      (HasFlux X 1 → ∀ b ∈ H, ActsBy X (show 1*b=b*1 by simp) 1) := by
  constructor
  · intro hx
    refine ⟨fun a f => Subgroup.mem_bot.mp (hx a f).choose,fun f b hb => ?_⟩
    obtain ⟨_,act⟩ := hx 1 f
    simpa only [swap,fluxTriple,inv_one] using act b hb
  · rintro ⟨s,t⟩ a f
    obtain rfl := s a f
    refine ⟨Subgroup.one_mem _,fun b hb => ?_⟩
    simpa only [swap,fluxTriple,inv_one] using t f b hb

omit [Fintype G] in
/-- Intersecting any triple with the canonical charge subcategory
retains precisely the representations trivial on its scalar subgroup. -/
theorem intersection_iff (P : DoubleTriple ω) (X : Z) :
    letI := P.normalH
    ((fluxTriple n (⊥ : Subgroup G)).objects h X ∧ P.objects h X) ↔
      (fluxTriple n P.H).swap.objects h X := by
  let := P.normalH
  rw [fluxTriple_iff,charge_iff]
  simp only [Subgroup.mem_bot]
  constructor
  · rintro ⟨s,t⟩
    refine ⟨s,fun f b hb => ?_⟩
    obtain ⟨_,act⟩ := t 1 f
    rw [← P.one_B n hb]
    exact act b hb
  · rintro ⟨s,t⟩
    refine ⟨s,fun a f => ?_⟩
    obtain rfl := s a f
    refine ⟨P.K.one_mem,fun b hb => ?_⟩
    rw [P.one_B n hb]
    exact t f b hb

end CatLib.DoubleTriple
