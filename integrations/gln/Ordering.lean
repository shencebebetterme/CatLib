/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:53:29 +08:00
-/
import integrations.gln.PrimeSubgroup
import integrations.gln.CurveTower
import CatLib.FusionCategory.Frobenius.ArithmeticCover
import Lean.Util.CollectAxioms

/-! # The congruence tower may be built on ordered configurations

Use the same local Galois action for both groups. The arithmetic group
of the fully ordered model embeds as an open subgroup of the colored
arithmetic group. The equality on open groups before imposing powers
is obtained from the uniqueness of the action on braid generators.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open External.Companion ArtinBraid BraidPadding ColoredBraid Sphere
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n p r e ℓ d : ℕ} {I : Type*} {m : ProfiniteInt₃} {f : F2}
  {H B : Subgroup (GroupOn n)}

theorem Restricts.natural {v : Hat H ≃ₜ* Hat H} {w : Hat B ≃ₜ* Hat B}
    (a : Restricts m f H v) (b : Restricts m f B w)
    (h : H ≤ B) (k : pureGroup n ≤ B) (x : Hat H) :
    Hat.map (Subgroup.inclusion h) (v x) = w (Hat.map (Subgroup.inclusion h) x) := by
  have inj : Function.Injective (Hat.map B.subtype) := by
    apply P1.p1_all.lex B _ _ B.subtype_injective
    left
    rw [Subgroup.range_subtype]
    exact Subgroup.finiteIndex_of_le k
  obtain ⟨u,s,eq⟩ := a
  obtain ⟨t,o,et⟩ := b
  have comm (y : Hat H) :
      Hat.map B.subtype (Hat.map (Subgroup.inclusion h) y) = Hat.map H.subtype y := by
    refine hat_ext ((Hat.map B.subtype).continuous.comp (Hat.map (Subgroup.inclusion h)).continuous)
      (Hat.map H.subtype).continuous ?_ y
    intro g
    change Hat.map B.subtype (Hat.map (Subgroup.inclusion h) (Hat.of g)) =
      Hat.map H.subtype (Hat.of g)
    rw [show Hat.map (Subgroup.inclusion h) (Hat.of g) = Hat.of (Subgroup.inclusion h g)
      from Hat.lift_of _ g]
    exact (Hat.lift_of _ (Subgroup.inclusion h g)).trans (Hat.lift_of (Hat.of.comp H.subtype) g).symm
  apply inj
  rw [comm,et,comm,eq,s.unique o]

theorem FromPair.natural {N : MarkedFrobenius (twists H) r p}
    {M : MarkedFrobenius (twists B) r p} (a : FromPair m f p H N.openAction)
    (b : FromPair m f p B M.openAction) (h : H ≤ B) (k : pureGroup n ≤ B)
    {j : primePowerGroup (twists H) r p →* primePowerGroup (twists B) r p}
    (c : Continuous j)
    (l : ∀ g, j (markPower (twists H) r p g) =
      markPower (twists B) r p (Subgroup.inclusion h g)) (x) :
    j (N.quotientAction x) = M.quotientAction (j x) := by
  obtain ⟨v,hv,ev⟩ := a
  obtain ⟨w,hw,ew⟩ := b
  obtain ⟨y,rfl⟩ := N.onto x
  obtain ⟨z,rfl⟩ := primeToMap_surjective y
  have comm (u : Hat H) :
      j (N.projection (primeToMap (completion H) p u)) =
        M.projection (primeToMap (completion B) p (Hat.map (Subgroup.inclusion h) u)) := by
    refine hat_ext (c.comp (N.continuous.comp primeToMap_continuous))
      (M.continuous.comp (primeToMap_continuous.comp
        (Hat.map (Subgroup.inclusion h)).continuous)) ?_ u
    intro g
    change j (N.projection (mark H p g)) =
      M.projection (primeToMap (completion B) p (Hat.map (Subgroup.inclusion h) (Hat.of g)))
    rw [show Hat.map (Subgroup.inclusion h) (Hat.of g) = Hat.of (Subgroup.inclusion h g)
      from Hat.lift_of _ g,N.marking,l]
    exact (M.marking _).symm
  rw [← N.commutes,ev,comm,comm,← M.commutes,ew,hv.natural hw h k]

namespace LocalPair

variable [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} (L : LocalPair ι)

def pureModel (n r : ℕ) : MarkedFrobenius (twists (pureGroup n)) r p :=
  (L.exists_model _ le_rfl r).choose

theorem pure_realizes (n r : ℕ) : FromPair L.m L.f p (pureGroup n) (L.pureModel n r).openAction :=
  (L.exists_model _ le_rfl r).choose_spec

theorem cover (w : Fin n → I) (large : n < p) (U : (L.model w r).QuotientAction e)
    (V : (L.pureModel n r).QuotientAction e)
    (R : MarkedFrobenius.Labels U (labels (stabilizer w))) :
    Nonempty (ArithmeticCover (includePure w) R V) := by
  have hp := Fact.out (p := p.Prime)
  have h := pure_cover _ (pure_le_stabilizer w)
  obtain ⟨j,c,a,k⟩ := completed_inclusion hp (label_order hp large) h r
  exact ArithmeticCover.exists_of_inclusion h R V c a k
    ((L.pure_realizes n r).natural (L.realizes w r) (pure_le_stabilizer w)
      (pure_le_stabilizer w) c k)

/-- To obtain the congruences on a colored space, it suffices to
construct the curve tower on the ordered cover. -/
theorem ordered_tower (w : Fin n → I) (large : n < p) (U : (L.model w r).QuotientAction e)
    (V : (L.pureModel n r).QuotientAction e) (D : Set U.Total)
    (tower : ∀ R : MarkedFrobenius.Labels U (labels (stabilizer w)),
      ∀ C : ArithmeticCover (includePure w) R V, CurveTower d ℓ (A := ProfiniteGrp.of V.Total)
        (C.map ⁻¹' D)) : CurveTower d ℓ (A := ProfiniteGrp.of U.Total) D := by
  obtain ⟨R⟩ := L.ordering w large U
  obtain ⟨C⟩ := L.cover w large U V R
  exact CurveTower.cover (B := ProfiniteGrp.of V.Total) C.map C.cont C.isOpenMap (tower R C)

/-- The arithmetic group used for the tower always exists. -/
theorem pure_actions (n r e : ℕ) :
    Nonempty ((L.pureModel n r).OpenAction e) ∧
    Nonempty ((L.pureModel n r).QuotientAction e) := by
  have : Group.FG (GroupOn n) := Group.fg_iff.mpr
    ⟨Set.range (generator n),by rw [generator,PresentedGroup.closure_range_of],Set.finite_range _⟩
  exact (L.pureModel n r).actions e

/-- Any chosen inclusion of the arithmetic ordering cover gives the
same pullback of the tests. -/
theorem tower_of_cover (w : Fin n → I) (large : n < p) (U : (L.model w r).QuotientAction e)
    (V : (L.pureModel n r).QuotientAction e) (D : Set U.Total)
    (R : MarkedFrobenius.Labels U (labels (stabilizer w)))
    (C : ArithmeticCover (includePure w) R V)
    (tower : CurveTower d ℓ (A := ProfiniteGrp.of V.Total) (C.map ⁻¹' D)) :
    CurveTower d ℓ (A := ProfiniteGrp.of U.Total) D := by
  refine L.ordered_tower w large U V D ?_
  intro R' C'
  rwa [C'.map_unique C]

end LocalPair

open Lean in
run_cmd do
  for name in [``NearIdentity.of_open, ``MarkedCover.quotient, ``primeTo_inclusion,
      ``LocalPair.ordering, ``completion_kernel, ``completed_inclusion, ``FromPair.natural,
      ``LocalPair.cover, ``LocalPair.pure_actions, ``LocalPair.ordered_tower,
      ``LocalPair.tower_of_cover] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Braids
