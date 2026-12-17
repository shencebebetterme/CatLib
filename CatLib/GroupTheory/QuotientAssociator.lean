/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:03:20 +08:00
-/
module

public import CatLib.GroupTheory.IsotropicDescent
public import CatLib.GroupTheory.ThirdAlternation

/-! # Quotient associators for isotropic subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.AbelianThreeCocycle
open scoped Classical
variable {E A : Type*} [CommGroup E] [CommGroup A] {L : Subgroup E}
  {ω : E → E → E → A} {c : E → E → A}
set_option maxHeartbeats 600000
variable {B : Type*} [CommGroup B] {p : E →* B} {q : E → A} {β γ : B → B → B → A}

/-- A normalized associator on B whose pullback to E admits a crossing
factoring in the second variable through B, with prescribed self-crossings. -/
structure QuotientTwist (p : E →* B) (q : E → A) (β : B → B → B → A) : Prop where
  cocycle : IsAssociatorCocycle β
  normalized : IsNormalizedAssociator β
  crossing : ∃ d : E → B → A,
    Laws (fun x y z => β (p x) (p y) (p z)) (fun x y => d x (p y)) ∧ ∀ x, d x (p x) = q x

namespace QuotientTwist

omit [CommGroup A] in
theorem fixed {f : E → A} (t : ∀ x, ∀ l ∈ p.ker, f (x*l) = f x)
    {x y : E} (e : p x = p y) : f x = f y := by
  have h : x/y ∈ p.ker := by rw [MonoidHom.mem_ker,map_div,e,div_self']
  simpa using t y (x/y) h

theorem of_adapted (sur : Function.Surjective p) (v : Laws ω c) (diag : ∀ x, c x x = q x)
    (r : ∀ x y, ∀ l ∈ p.ker, ω x y l = 1)
    (m : ∀ x y, ∀ l ∈ p.ker, ω x l y = 1)
    (f : ∀ x y, ∀ l ∈ p.ker, ω l x y = 1)
    (u : ∀ x, ∀ l ∈ p.ker, c x l = 1) :
    ∃ β, QuotientTwist p q β := by
  obtain ⟨s,hs⟩ := sur.hasRightInverse
  let β (x y z : B) := ω (s x) (s y) (s z)
  have last (x y z l : E) (hl : l ∈ p.ker) : ω x y (z*l) = ω x y z := by
    simpa only [r _ _ l hl,one_mul,mul_one] using v.pentagon x y z l
  have mid (x y z l : E) (hl : l ∈ p.ker) : ω x (y*l) z = ω x y z := by
    simpa only [m _ _ l hl,r _ _ l hl,one_mul,mul_one,mul_comm l z,last _ _ _ l hl] using
      (v.pentagon x y l z).symm
  have fst (x y z l : E) (hl : l ∈ p.ker) : ω (x*l) y z = ω x y z := by
    simpa only [f _ _ l hl,m _ _ l hl,one_mul,mul_one,mul_comm l y,mid _ _ _ l hl] using
      v.pentagon x l y z
  have pull (x y z : E) : β (p x) (p y) (p z) = ω x y z := by
    unfold β
    rw [fixed (f := fun t => ω t _ _) (fun t => fst t _ _) (hs (p x)),
      fixed (f := fun t => ω x t _) (fun t => mid x t _) (hs (p y)),
      fixed (f := ω x y) (last x y) (hs (p z))]
  have h : IsAssociatorCocycle β := by
    intro a b c d
    obtain ⟨x,rfl⟩ := sur a
    obtain ⟨y,rfl⟩ := sur b
    obtain ⟨z,rfl⟩ := sur c
    obtain ⟨w,rfl⟩ := sur d
    simp only [← map_mul,pull]
    exact v.pentagon x y z w
  have d (x y : E) : c x (s (p y)) = c x y := by
    refine fixed (f := c x) (fun z l hl => ?_) (hs (p y))
    simpa only [m _ _ l hl,r _ _ l hl,u x l hl,mul_one,one_mul] using v.hexagon_right x z l
  refine ⟨β,h,h.normalized_of_middle (fun _ _ => m _ _ _ (hs 1)),fun x y => c x (s y),
    ?_,fun x => (d x x).trans (diag x)⟩
  simp only [pull,d]
  exact v

theorem exists_of_isotropic [Finite E] (sur : Function.Surjective p)
    (q : quadraticForms E A) (iso : ∀ l ∈ p.ker, q.val l = 1) :
    ∃ β, QuotientTwist p q.val β := by
  obtain ⟨v,d⟩ := exists_cocycle q
  obtain ⟨_,_,w,e,t,h,g,u⟩ := (Representatives.choose p.ker).adapted
    (show Laws v.val.1 v.val.2 from v.property) (fun l hl => (d l).trans (iso l hl))
  exact of_adapted sur w (fun x => (e x).trans (d x)) t h g u

theorem soft (t : QuotientTwist p q β) (sur : Function.Surjective p) : IsSoft β := by
  obtain ⟨d,v,_⟩ := t.crossing
  intro a
  obtain ⟨x,rfl⟩ := sur a
  refine ⟨d x,fun b c => ?_⟩
  obtain ⟨y,rfl⟩ := sur b
  obtain ⟨z,rfl⟩ := sur c
  have e := v.hexagon_right x y z
  rw [map_mul] at e
  rw [doubleTheta,rightConjugation_of_commute (mul_comm (p x) (p y * p z)),
    rightConjugation_of_commute (mul_comm (p x) (p y))]
  apply Additive.ofMul.injective
  replace e := congrArg Additive.ofMul e
  simp only [ofMul_mul,ofMul_div] at e ⊢
  linear_combination (norm := abel) -e

end QuotientTwist
end CatLib.AbelianThreeCocycle
