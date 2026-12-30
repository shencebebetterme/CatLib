/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:53:14 +08:00
-/
import integrations.gln.ColoredAction

/-! # Frobenius automorphisms of the colored braid groups

The cyclotomic condition becomes an honest p-th power on the maximal
prime-to-p quotient. We can then impose meridian powers of any order.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open PadicSections.GrothendieckTeichmullerTheory.K

variable {G : Type} [Group G] {p n : ℕ}

theorem descend_completion (hp : p.Prime) (v : Hat G ≃ₜ* Hat G) :
    ∃ φ : primeCompletion G p ≃ₜ* primeCompletion G p,
      ∀ x : Hat G, φ (primeToMap (completion G) p x) = primeToMap (completion G) p (v x) := by
  let s := primeToMap (completion G) p
  have factor (u : Hat G ≃ₜ* Hat G) :
      ∃ t : primeCompletion G p →* primeCompletion G p, Continuous t ∧
        ∀ x, t (s x) = s (u x) :=
    (primeToGroup_away hp).factor (s := s.comp u.toMulEquiv.toMonoidHom)
      (primeToMap_continuous.comp u.continuous)
  obtain ⟨t,c,e⟩ := factor v
  obtain ⟨r,d,f⟩ := factor v.symm
  have left : Function.LeftInverse r t := by
    intro x
    obtain ⟨x,rfl⟩ := (show Function.Surjective s from primeToMap_surjective) x
    rw [e,f,v.symm_apply_apply]
  have right : Function.RightInverse r t := by
    intro x
    obtain ⟨x,rfl⟩ := (show Function.Surjective s from primeToMap_surjective) x
    rw [f,e,v.apply_symm_apply]
  exact ⟨⟨⟨⟨t,r,left,right⟩,map_mul t⟩,c,d⟩,e⟩

def FromPair (m : ProfiniteInt₃) (f : F2) (p : ℕ) (H : Subgroup (GroupOn n))
    (φ : primeCompletion H p ≃ₜ* primeCompletion H p) : Prop :=
  ∃ v : Hat H ≃ₜ* Hat H, Restricts m f H v ∧
    ∀ x : Hat H, φ (primeToMap (completion H) p x) = primeToMap (completion H) p (v x)

theorem meridians_of_pair (hp : p.Prime) (H : Subgroup (GroupOn n)) (h : (endpointPerm n).ker ≤ H)
    {m : ProfiniteInt₃} {f : F2} (hm : Exponent m p) (a : IsGrothendieckTeichmullerPair m f) :
    ∃ φ : primeCompletion H p ≃ₜ* primeCompletion H p, FromPair m f p H φ ∧
      MeridianAction φ (mark H p '' Sphere.twists H) p := by
  obtain ⟨v,acts,disks⟩ := on_cover H h a
  obtain ⟨φ,e⟩ := descend_completion hp v
  refine ⟨φ,⟨v,acts,e⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨b,hb⟩ := disks x hx
  let s : Hat H →ₜ* primeCompletion H p :=
    ⟨primeToMap (completion H) p,primeToMap_continuous⟩
  refine ⟨s b,(e (Hat.of x)).trans ?_⟩
  change s (v (Hat.of x)) = s b * s (Hat.of x)^p * (s b)⁻¹
  rw [hb,map_mul,map_mul,map_inv,lp_map,hm.power hp (primeToGroup_away hp)]

theorem meridians (hp : p.Prime) (H : Subgroup (GroupOn n)) (h : (endpointPerm n).ker ≤ H) :
    ∃ φ : primeCompletion H p ≃ₜ* primeCompletion H p,
      MeridianAction φ (mark H p '' Sphere.twists H) p := by
  obtain ⟨m,f,hm,a⟩ := frobenius_pair hp
  obtain ⟨φ,_,d⟩ := meridians_of_pair hp H h hm a
  exact ⟨φ,d⟩

open ColoredBraid Sphere in
theorem colored {I : Type*} (w : Fin n → I) (hp : p.Prime) :
    ∃ φ : primeCompletion (stabilizer w) p ≃ₜ* primeCompletion (stabilizer w) p,
      MeridianAction φ (mark _ p '' twists (stabilizer w)) p :=
  meridians hp _ (pure_le_stabilizer w)

open Lean in
run_cmd do
  for name in [``teich_action, ``permutation_action, ``on_cover, ``descend_completion,
      ``meridians, ``colored] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Braids
