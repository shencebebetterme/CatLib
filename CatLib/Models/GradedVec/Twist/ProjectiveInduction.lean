/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:50:38 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSimple

/-! # Inducing a projective centralizer representation

Choose arrows s_a : g → a in the conjugation groupoid with s_g = 1.
For x : a → b write c = s_a x s_b⁻¹ ∈ C_G(g). In these coordinates
the induced transport is θ_g(s_a,x) θ_g(c,s_b)⁻¹ π(c).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec
open scoped Classical
universe u
variable {G : Type u} [Group G] {g : G}

/-- A choice of conjugating element s_a with g s_a = s_a a and s_g = 1. -/
structure ConjugacySection (g : G) where
  /-- The representative s_a is used on the conjugacy class of g. -/
  rep : G → G
  /-- The chosen representative at the basepoint is 1. -/
  base : rep g = 1
  /-- Each s_a is an arrow of the conjugation groupoid. -/
  arrow : ∀ a, IsConj g a → g * rep a = rep a * a

namespace ConjugacySection

/-- A normalized section exists for any group and basepoint. -/
def choose (g : G) : ConjugacySection g where
  rep a := if a = g then 1 else if h : IsConj g a then (isConj_iff_rightArrow.mp h).choose else 1
  base := by simp
  arrow a ha := by
    by_cases e : a=g
    · subst a; simp
    · simpa only [e,ite_false,dite_eq_left ha] using (isConj_iff_rightArrow.mp ha).choose_spec

variable (s : ConjugacySection g) {a b c : G}

/-- The residual centralizer element c of an arrow x : a → b is determined by
c s_b = s_a x. -/
def residue (ha : IsConj g a) {x : G} (p : a*x=x*b) : Subgroup.centralizer ({g} : Set G) :=
  ⟨s.rep a * x * (s.rep b)⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr (by
    have hb := ha.trans (isConj_iff_rightArrow.mpr ⟨x,p⟩)
    apply mul_right_cancel (b := s.rep b)
    rw [mul_assoc _ g, s.arrow b hb, ← mul_assoc _ (s.rep b), inv_mul_cancel_right,
      mul_assoc g, inv_mul_cancel_right, ← mul_assoc g,s.arrow a ha,mul_assoc,← p,mul_assoc])⟩

theorem residue_spec (ha : IsConj g a) {x : G} (p : a*x=x*b) :
    (s.residue ha p).val * s.rep b = s.rep a * x := inv_mul_cancel_right _ _

theorem residue_mul (ha : IsConj g a) (hb : IsConj g b) {x y : G} (p : a*x=x*b)
    (q : b*y=y*c) (t : a*(x*y)=(x*y)*c) : s.residue ha p * s.residue hb q = s.residue ha t := by
  apply Subtype.ext
  apply mul_right_cancel (b := s.rep c)
  rw [Subgroup.coe_mul,mul_assoc,s.residue_spec hb q,← mul_assoc,s.residue_spec ha p,
    s.residue_spec ha t,mul_assoc]

variable {k : Type u} [Field k] {ω : G → G → G → kˣ}
local notation "θ" => doubleTheta ω g

/-- Change of section coefficient θ_g(s_a,x) / θ_g(c,s_b) for an arrow x : a → b. -/
def weight (ω : G → G → G → kˣ) (ha : IsConj g a) {x : G} (p : a*x=x*b) : kˣ :=
  doubleTheta ω g (s.rep a) x / doubleTheta ω g (s.residue ha p).val (s.rep b)

/-- The change of section converts the multiplier on C_G(g) to the original
groupoid multiplier θ_a(x,y). -/
theorem weight_mul (h : IsAssociatorCocycle ω) (ha : IsConj g a) (hb : IsConj g b)
    {x y : G} (p : a*x=x*b) (q : b*y=y*c) (t : a*(x*y)=(x*y)*c) :
    s.weight ω ha p * s.weight ω hb q * centralizerMultiplier ω g (s.residue ha p) (s.residue hb q) =
      doubleTheta ω a x y * s.weight ω ha t := by
  let i := s.residue ha p
  let j := s.residue hb q
  have e : rightConjugation (s.rep a) g = a :=
    mul_left_cancel ((ConjugationAction.target_eq g _).symm.trans (s.arrow a ha))
  have fixed : rightConjugation i.val g = g := mul_left_cancel
    ((ConjugationAction.target_eq g _).symm.trans (Subgroup.mem_centralizer_singleton_iff.mp i.property).symm)
  have h₁ := doubleTheta_cocycle h g (s.rep a) x y
  have h₂ := doubleTheta_cocycle h g i.val (s.rep b) y
  have h₃ := doubleTheta_cocycle h g i.val j.val (s.rep c)
  rw [e] at h₁
  rw [fixed,show i.val * s.rep b = s.rep a * x from s.residue_spec ha p] at h₂
  rw [fixed,show j.val * s.rep c = s.rep b * y from s.residue_spec hb q] at h₃
  unfold weight centralizerMultiplier
  rw [← s.residue_mul ha hb p q t,Subgroup.coe_mul,div_mul_div_comm,div_mul_eq_mul_div,
    ← mul_div_assoc,div_eq_div_iff_mul_eq_mul]
  change θ (s.rep a) x * θ (s.rep b) y * θ i j * θ (i.val*j.val) (s.rep c) =
    doubleTheta ω a x y * θ (s.rep a) (x*y) * (θ i (s.rep b) * θ j (s.rep c))
  rw [← h₁,mul_assoc _ (θ i j),h₃]
  calc
    _ = θ (s.rep a) x * (θ (s.rep b) y * θ i (s.rep b*y)) * θ j (s.rep c) := by ac_rfl
    _ = _ := by rw [← h₂]; ac_rfl

variable {V : Type u} [AddCommGroup V] [Module k V]
  (π : ProjectiveRightAction (centralizerMultiplier ω g) V)

/-- A copy of V in every degree conjugate to g and the zero space in the other degrees. -/
def diagram (k : Type u) [Field k] (g : G) (V : Type u) [AddCommGroup V] [Module k V] :
    Discrete G ⥤ ModuleCat.{u} k :=
  Discrete.functor fun a => ModuleCat.of k (PLift (IsConj g a) → V)

/-- On the orbit, evaluation at a proof of g ∼ a identifies the fibre with V. -/
def eval (k : Type u) [Field k] (V : Type u) [AddCommGroup V] [Module k V] (ha : IsConj g a) :
    (PLift (IsConj g a) → V) ≃ₗ[k] V where
  toFun v := v ⟨ha⟩
  invFun v _ := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Induced transport along x, given in the chosen coordinates by the scaled operator π(c). -/
def transport (x : G) (p : a*x=x*b) :
    (PLift (IsConj g a) → V) ≃ₗ[k] (PLift (IsConj g b) → V) := by
  by_cases ha : IsConj g a
  · have hb := ha.trans (isConj_iff_rightArrow.mpr ⟨x,p⟩)
    exact (eval k V ha).trans ((π.act (s.residue ha p)).trans
      ((LinearEquiv.smulOfUnit (s.weight ω ha p)).trans (eval k V hb).symm))
  · have hb : ¬IsConj g b := fun e => ha (e.trans (isConj_iff_rightArrow.mpr ⟨x,p⟩).symm)
    let : IsEmpty (PLift (IsConj g a)) := ⟨fun i => ha i.down⟩
    let : IsEmpty (PLift (IsConj g b)) := ⟨fun i => hb i.down⟩
    exact LinearEquiv.ofSubsingleton _ _

theorem transport_apply (ha : IsConj g a) (hb : IsConj g b) {x : G} (p : a*x=x*b)
    (v : PLift (IsConj g a) → V) :
    s.transport π x p v ⟨hb⟩ = (s.weight ω ha p : k) • π.act (s.residue ha p) (v ⟨ha⟩) := by
  unfold transport
  split
  · rfl
  · contradiction

/-- Projective induction along a conjugacy class, as an actual graded action. -/
def induce (h : IsAssociatorCocycle ω) : ConjugationAction ω (diagram k g V) where
  transport := s.transport π
  comp := by
    intro a b c x y p q v
    change PLift (IsConj g a) → V at v
    have t : a*(x*y)=(x*y)*c := by rw [← mul_assoc,p,mul_assoc,q,mul_assoc]
    change s.transport π y q (s.transport π x p v) =
      ((doubleTheta ω a x y : kˣ) : k) • s.transport π (x*y) t v
    funext ⟨hc⟩
    have hb := hc.trans (isConj_iff_rightArrow.mpr ⟨y,q⟩).symm
    have ha := hb.trans (isConj_iff_rightArrow.mpr ⟨x,p⟩).symm
    rw [Pi.smul_apply,s.transport_apply π hb hc q,s.transport_apply π ha hb p,
      s.transport_apply π ha hc t,map_smul,π.comp,s.residue_mul ha hb p q t]
    simp only [smul_smul,← mul_assoc]
    rw [mul_comm (s.weight ω hb q : k),← Units.val_mul,← Units.val_mul,← Units.val_mul,
      s.weight_mul h ha hb p q t]

/-- At the basepoint the chosen action is exactly π. The two factors θ_g(1,x)
and θ_g(x,1) disappear by normalization. -/
theorem transport_base (n : IsNormalizedAssociator ω) (x : Subgroup.centralizer ({g} : Set G))
    (v : PLift (IsConj g g) → V) :
    s.transport π x.val (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm v
        ⟨IsConj.refl g⟩ = π.act x (v ⟨IsConj.refl g⟩) := by
  let p := (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
  have e : s.residue (IsConj.refl g) p = x := by
    apply Subtype.ext
    simpa only [s.base,mul_one,one_mul] using s.residue_spec (IsConj.refl g) p
  rw [s.transport_apply π (IsConj.refl g) (IsConj.refl g) p,weight,e,s.base]
  simp [doubleTheta,n.left,n.middle,n.right]

variable [Fintype G] [FiniteDimensional k V] (h : IsAssociatorCocycle ω)
  (n : IsNormalizedAssociator ω)
open TwistedDouble

/-- The central graded space induced from π has a copy of its representation space
at each degree in [g] and half-braiding given by the corrected transports. -/
def inducedCenter : Center (TwistedGradedVec ω h) :=
  let X : TwistedGradedVec ω h := ⟨diagram k g V,Set.toFinite _,fun a =>
    inferInstanceAs (Module.Finite k (PLift (IsConj g a) → V))⟩
  ConjugationAction.centerObject (X := X) h (s.induce π h)

/-- The finite right double module induced from the projective C_G(g)-representation π. -/
def inducedModule : RightModules h n := recoveredModule n (s.inducedCenter π h)

local notation "R" => moduleRepresentation h n (inducedModule s π h n)

/-- Induction of a nonzero projective representation has support exactly [g]. -/
theorem induced_support [Nontrivial V] : SupportedOn R g := by
  intro a
  let e : flux R a ≃ₗ[k] (PLift (IsConj g a) → V) := recoveredFlux n (s.inducedCenter π h) a
  constructor
  · intro nt
    by_contra ne
    have : IsEmpty (PLift (IsConj g a)) := ⟨fun h => ne h.down⟩
    exact (not_nontrivial_iff_subsingleton.mpr inferInstance) e.injective.nontrivial
  · intro ha
    exact ((e.trans (eval k V ha)).symm.injective.nontrivial)

/-- Restricting the induced module back to its g-flux gives π, including the
specified linear lifts of all projective operators. -/
def restrictionIso : (centralizerRepresentation R g).IntertwiningEquiv π where
  equiv := (recoveredFlux n (s.inducedCenter π h) g).trans (eval k V (IsConj.refl g))
  comm x v := by
    let p := (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm
    let Z := s.inducedCenter π h
    let e : flux R g ≃ₗ[k] (PLift (IsConj g g) → V) := recoveredFlux n Z g
    have eq : e (fluxTransport R x.val p v) = s.transport π x.val p (e v) :=
      (recoveredFlux_transport n Z x.val p v).trans
        (TwistedGradedVec.centralTransport_centerObject (X := Z.1) (s.induce π h) x.val p _)
    exact (congrFun eq ⟨IsConj.refl g⟩).trans (s.transport_base π n x (e v))

/-- Projective induction takes irreducibles of C_G(g) to simple objects of Repᵣ(D). -/
theorem simple_induced (irr : π.Irreducible) : Simple (s.inducedModule π h n) := by
  have := irr.1
  exact (simple_iff_orbit_irreducible _).mpr
    ⟨g,s.induced_support π h n,(s.restrictionIso π h n).irreducible irr⟩

/-- The induced module has dimension |[g]| dim π. -/
theorem finrank_induced [Nontrivial V] :
    Module.finrank k (underlying h n (s.inducedModule π h n)) =
      Nat.card (conjugatesOf g) * Module.finrank k V := by
  rw [finrank_of_supportedOn R (s.induced_support π h n), (s.restrictionIso π h n).equiv.finrank_eq]

end ConjugacySection
end CatLib
