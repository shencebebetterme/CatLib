/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:54:34 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.ProjectiveInduction

/-! # Classification of simple right modules of D^ω(G)

On a fixed conjugacy class [g], an intertwiner of the projective C_G(g)
representations extends by transport along the arrows s_a. This proves uniqueness
of the induced simple module and independence of the chosen conjugators.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec TwistedDouble TwistedGradedVec
open scoped Classical
universe u
variable {G k : Type u} [Group G] [Field k] {g : G} {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {n : IsNormalizedAssociator ω}

namespace ConjugacySection
variable (s : ConjugacySection g)

/-- In any θ-projective action, following s_a and then x is the same as
applying the residual centralizer operator and then s_b, up to the section weight. -/
theorem transport_residue {V : Discrete G ⥤ ModuleCat.{u} k} (r : ConjugationAction ω V)
    (n : IsNormalizedAssociator ω) {a b : G} (ha : IsConj g a) (hb : IsConj g b)
    {x : G} (p : a*x=x*b) (v : V.obj ⟨g⟩) :
    r.transport x p (r.transport (s.rep a) (s.arrow a ha) v) =
      (s.weight ω ha p : k) • r.transport (s.rep b) (s.arrow b hb)
        ((r.centralizerAction n g).act (s.residue ha p) v) := by
  let i := s.residue ha p
  let q := (Subgroup.mem_centralizer_singleton_iff.mp i.property).symm
  change _ = (s.weight ω ha p : k) • r.transport (s.rep b) (s.arrow b hb)
    (r.transport i.val q v)
  rw [r.comp,r.comp,smul_smul,← Units.val_mul,weight,div_mul_cancel]
  have same {y z : G} (e : y = z) (p : g*y=y*b) (q : g*z=z*b) :
      r.transport y p v = r.transport z q v := by subst z; rfl
  exact congrArg (fun w => (doubleTheta ω g (s.rep a) x).val • w)
    (same (s.residue_spec ha p).symm _ _)

variable [Fintype G] {M N : TwistedDouble.RightModules h n}
  (m : SupportedOn (moduleRepresentation h n M) g) (l : SupportedOn (moduleRepresentation h n N) g)
  (e : (centralizerRepresentation (moduleRepresentation h n M) g).IntertwiningEquiv
    (centralizerRepresentation (moduleRepresentation h n N) g))
local notation "R" => moduleRepresentation h n

/-- Extend an intertwiner on M_g to degree a by r^N_{s_a} e (r^M_{s_a})⁻¹.
Outside [g] both spaces are zero. -/
def extend (a : G) : flux (R M) a ≃ₗ[k] flux (R N) a := by
  by_cases ha : IsConj g a
  · exact (fluxTransport (R M) (s.rep a) (s.arrow a ha)).symm.trans
      (e.equiv.trans (fluxTransport (R N) (s.rep a) (s.arrow a ha)))
  · have := not_nontrivial_iff_subsingleton.mp (mt (m a).mp ha)
    have := not_nontrivial_iff_subsingleton.mp (mt (l a).mp ha)
    exact LinearEquiv.ofSubsingleton _ _

theorem extend_rep {a : G} (ha : IsConj g a) (v : flux (R M) g) :
    s.extend m l e a (fluxTransport (R M) (s.rep a) (s.arrow a ha) v) =
      fluxTransport (R N) (s.rep a) (s.arrow a ha) (e.equiv v) := by
  unfold extend
  split
  · simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  · contradiction

/-- The extension simultaneously intertwines every conjugation arrow, because
the residual centralizer operators commute with e and the two weights agree. -/
theorem extend_transport {a b : G} (x : G) (p : a*x=x*b) (v : flux (R M) a) :
    s.extend m l e b (fluxTransport (R M) x p v) =
      fluxTransport (R N) x p (s.extend m l e a v) := by
  by_cases ha : IsConj g a
  · have hb := ha.trans (isConj_iff_rightArrow.mpr ⟨x,p⟩)
    obtain ⟨w,rfl⟩ := (fluxTransport (R M) (s.rep a) (s.arrow a ha)).surjective v
    have step (P : TwistedDouble.RightModules h n) (v : flux (R P) g) :
        fluxTransport (R P) x p (fluxTransport (R P) (s.rep a) (s.arrow a ha) v) =
        (s.weight ω ha p : k) • fluxTransport (R P) (s.rep b) (s.arrow b hb)
          ((centralizerRepresentation (R P) g).act (s.residue ha p) v) :=
      s.transport_residue (fluxAction (R P)) n ha hb p v
    rw [step, map_smul,s.extend_rep m l e hb,s.extend_rep m l e ha,step,e.comm]
  · have := not_nontrivial_iff_subsingleton.mp (mt (m a).mp ha)
    simp only [Subsingleton.elim v 0,map_zero]

/-- Isomorphic centralizer representations on the same orbit give isomorphic
double modules, by extending the iso and lifting the resulting central map. -/
def moduleIso : M ≅ N := by
  let F := centerFunctor (h := h) (n := n)
  let d : (F.obj M).1 ≅ (F.obj N).1 :=
    ObjectProperty.isoMk _ (Discrete.natIso fun ⟨a⟩ => (s.extend m l e a).toModuleIso)
  let f : F.obj M ⟶ F.obj N := homOfTransport d.hom (by
    intro a b x p v
    have hM := centralTransport_centerObject (X := (F.obj M).1) (fluxAction (R M)) x p v
    have hN := centralTransport_centerObject (X := (F.obj N).1) (fluxAction (R N)) x p (s.extend m l e a v)
    exact (congrArg (s.extend m l e b) hM).trans ((s.extend_transport m l e x p v).trans hN.symm))
  exact F.preimageIso (@Center.isoMk _ _ _ _ _ f (inferInstanceAs (IsIso d.hom)))

end ConjugacySection

namespace TwistedDouble
variable [Fintype G] {M N : TwistedDouble.RightModules h n}
local notation "R" => moduleRepresentation h n

/-- A module isomorphism restricts to an isomorphism of the projective
centralizer representations on any prescribed degree. -/
def centralizerIso (i : M ≅ N) (g : G) :
    (centralizerRepresentation (R M) g).IntertwiningEquiv (centralizerRepresentation (R N) g) where
  equiv := ((GradedVec.eval k g).mapIso ((Center.forget (TwistedGradedVec ω h)).mapIso
    ((centerFunctor (h := h) (n := n)).mapIso i))).toLinearEquiv
  comm x v := mapFlux_transport i.hom x.val
    (Subgroup.mem_centralizer_singleton_iff.mp x.property).symm v

/-- For a fixed conjugacy class, restriction to the representative g detects
isomorphism classes. This works for arbitrary modules supported on [g]. -/
theorem iso_iff_centralizerIso (m : SupportedOn (R M) g) (l : SupportedOn (R N) g) :
    Nonempty (M ≅ N) ↔ Nonempty ((centralizerRepresentation (R M) g).IntertwiningEquiv
      (centralizerRepresentation (R N) g)) :=
  ⟨fun ⟨i⟩ => ⟨centralizerIso i g⟩, fun ⟨e⟩ => ⟨(ConjugacySection.choose g).moduleIso m l e⟩⟩

variable (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  {V : Type u} [AddCommGroup V] [Module k V] [FiniteDimensional k V]

/-- Each irreducible θ_g-projective representation π occurs in exactly one
simple isomorphism class of D^ω(G)-modules with nonzero g-flux. -/
theorem exists_unique_simple_of_projective
    (π : ProjectiveRightAction (centralizerMultiplier ω g) V) (irr : π.Irreducible) :
    ∃ M : Rep h n, Simple M ∧ Nonempty ((centralizerRepresentation (R M) g).IntertwiningEquiv π) ∧
      ∀ N : Rep h n, Simple N → Nonempty ((centralizerRepresentation (R N) g).IntertwiningEquiv π) →
        Nonempty (M ≅ N) := by
  let s := ConjugacySection.choose g
  have := irr.1
  refine ⟨s.inducedModule π h n, s.simple_induced π h n irr, ⟨s.restrictionIso π h n⟩, ?_⟩
  rintro N simple ⟨e⟩
  have : Nontrivial (flux (R N) g) := e.equiv.symm.injective.nontrivial
  exact ⟨s.moduleIso (s.induced_support π h n) (supportedOn_of_simple N simple g)
    ((s.restrictionIso π h n).trans e.symm)⟩

end TwistedDouble
end CatLib
