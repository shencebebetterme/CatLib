/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:00:05 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Finite
public import CatLib.Models.GradedVec.Twist.DoubleClassification
public import CatLib.RepresentationTheory.ProjectiveIrrep

/-! # Simple classes of the twisted quantum double

Choose a representative g in each conjugacy class. Projective induction gives
the bijection ⨿_[g] Irr_{θ_g}(C_G(g)) ≃ O(Repᵣ(D^ω(G))) over any field.
See Witherspoon, *The representation ring of the twisted quantum double of a
finite group*, §2. No semisimplicity assumption is needed for this parametrization.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}

/-- The chosen basepoint g ∈ c for projective induction from C_G(g). -/
def classRep (c : ConjClasses G) : G := c.exists_rep.choose

@[simp] theorem mk_classRep (c : ConjClasses G) : ConjClasses.mk (classRep c) = c :=
  c.exists_rep.choose_spec

/-- A simple label is a class c = [g] together with an element of Irr_{θ_g}(C_G(g)). -/
abbrev SimpleLabel (ω : G → G → G → kˣ) :=
  Σ c : ConjClasses G, ProjectiveIrrepClass (centralizerMultiplier ω (classRep c))

variable [Fintype G] (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
  {g t : G}

/-- The object of the braided category induced from π on the orbit [g]. -/
def simpleModule (P : ProjectiveIrrep (centralizerMultiplier ω g)) : Rep h n :=
  (ConjugacySection.choose g).inducedModule P.action h n

instance (P : ProjectiveIrrep (centralizerMultiplier ω g)) : Simple (simpleModule h n P) :=
  (ConjugacySection.choose g).simple_induced P.action h n P.irreducible

/-- The class [Ind π] of the induced simple object. -/
def inducedSimpleClass (P : ProjectiveIrrep (centralizerMultiplier ω g)) :
    SimpleClass (Rep h n) := SimpleClass.of (simpleModule h n P)

/-- On a fixed orbit, Ind π ≅ Ind σ exactly when π ≅ σ as projective actions. -/
theorem inducedSimpleClass_eq_iff (P Q : ProjectiveIrrep (centralizerMultiplier ω g)) :
    inducedSimpleClass h n P = inducedSimpleClass h n Q ↔
      Nonempty (P.action.IntertwiningEquiv Q.action) := by
  have := P.irreducible.1
  have := Q.irreducible.1
  let s := ConjugacySection.choose g
  unfold inducedSimpleClass
  rw [SimpleClass.of_eq_iff]
  constructor
  · rintro ⟨i⟩
    exact ⟨(s.restrictionIso P.action h n).symm.trans
      ((centralizerIso i g).trans (s.restrictionIso Q.action h n))⟩
  · rintro ⟨e⟩
    exact ⟨s.moduleIso (s.induced_support P.action h n) (s.induced_support Q.action h n)
      ((s.restrictionIso P.action h n).trans (e.trans (s.restrictionIso Q.action h n).symm))⟩

/-- Projective induction descends to Irr_{θ_g}(C_G(g)) and is injective there. -/
def inductionEmbedding (g : G) :
    ProjectiveIrrepClass (centralizerMultiplier ω g) ↪ SimpleClass (Rep h n) where
  toFun := Quotient.lift (inducedSimpleClass h n)
    (fun P Q e => (inducedSimpleClass_eq_iff h n P Q).mpr e)
  inj' := by
    intro p q
    induction p using Quotient.inductionOn with
    | _ P =>
      induction q using Quotient.inductionOn with
      | _ Q => exact fun eq => Quotient.sound ((inducedSimpleClass_eq_iff h n P Q).mp eq)

/-- Images of induction from distinct conjugacy classes are disjoint. -/
theorem isConj_of_induction_eq (p : ProjectiveIrrepClass (centralizerMultiplier ω g))
    (q : ProjectiveIrrepClass (centralizerMultiplier ω t))
    (e : inductionEmbedding h n g p = inductionEmbedding h n t q) : IsConj g t := by
  induction p using Quotient.inductionOn with
  | _ P =>
    induction q using Quotient.inductionOn with
    | _ Q =>
      change inducedSimpleClass h n P = inducedSimpleClass h n Q at e
      unfold inducedSimpleClass at e
      obtain ⟨i⟩ := SimpleClass.of_eq_iff.mp e
      have := P.irreducible.1
      have := Q.irreducible.1
      have : Nontrivial (flux (moduleRepresentation h n (simpleModule h n P)) g) :=
        ((ConjugacySection.choose g).induced_support P.action h n g).mpr (IsConj.refl g)
      exact (((ConjugacySection.choose t).induced_support Q.action h n g).mp
        (centralizerIso i g).equiv.injective.nontrivial).symm

/-- Simple D^ω(G)-modules are classified by pairs ([g], [π]). The forward map
is projective induction, and the inverse takes the nonzero fibre at the chosen g. -/
def simpleClassification : SimpleLabel ω ≃ SimpleClass (Rep h n) :=
  Equiv.ofBijective (fun z => inductionEmbedding h n (classRep z.1) z.2) (by
    constructor
    · rintro ⟨c,p⟩ ⟨d,q⟩ e
      have cd : c = d := by
        simpa only [mk_classRep] using ConjClasses.mk_eq_mk_iff_isConj.mpr
          (isConj_of_induction_eq h n p q e)
      subst d
      exact congrArg (Sigma.mk c) ((inductionEmbedding h n (classRep c)).injective e)
    · intro i
      let M : RightModules h n := i.rep
      have simple : Simple M := SimpleClass.simple_rep i
      obtain ⟨a,support,_⟩ := (simple_iff_orbit_irreducible M).mp simple
      let c := ConjClasses.mk a
      let g := classRep c
      have := (support g).mpr (ConjClasses.mk_eq_mk_iff_isConj.mp (mk_classRep c).symm)
      let P : ProjectiveIrrep (centralizerMultiplier ω g) :=
        ⟨FGModuleCat.of k (flux (moduleRepresentation h n M) g),
          centralizerRepresentation (moduleRepresentation h n M) g,
          centralizer_irreducible_of_simple M simple g⟩
      refine ⟨⟨c, Quotient.mk _ P⟩, ?_⟩
      change inducedSimpleClass h n P = i
      apply Eq.trans _ (SimpleClass.of_rep i)
      unfold inducedSimpleClass
      apply SimpleClass.of_eq_iff.mpr
      let s := ConjugacySection.choose g
      exact ⟨s.moduleIso (s.induced_support P.action h n) (supportedOn_of_simple M simple g)
        (s.restrictionIso P.action h n)⟩)

end CatLib.TwistedDouble
