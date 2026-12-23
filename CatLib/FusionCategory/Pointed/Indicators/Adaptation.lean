/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:40:31 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorAdaptation
public import CatLib.Models.GradedVec.Twist.SubgroupGauge
public import CatLib.TensorCategory.Module.BimoduleLift
public import CatLib.FusionCategory.Pointed.Indicators.StabilizerSum

/-! # Adapting group-theoretical data and the resulting indicator formula -/

public section
namespace CatLib.GroupIndicator
open CategoryTheory MonoidalCategory GradedVec.SubgroupAlgebra TwistedGradedVec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000
set_option synthInstance.maxSize 512
set_option maxRecDepth 4096

section
universe u
variable {G k : Type u} [Group G] [Finite G] [Field k]
  {ω v : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (l : IsAssociatorCocycle v)
  {H : Subgroup G} {ψ φ : H → H → kˣ} (p : IsSubgroupAlgebraCochain ω H ψ)
  (s : IsSubgroupAlgebraCochain v H φ)

/-- The gauge equivalence on graded spaces lifts to the relative tensor products
of subgroup bimodules. -/
theorem gauge_equivalence {j : G → G → kˣ} (e : IsAssociatorGauge ω v j)
    (r : ∀ a b : H, ψ a b * j a b = φ a b) :
    ∃ E : GroupTheoreticalCategory h H ψ p ≌ GroupTheoreticalCategory l H φ s,
      Nonempty E.functor.Monoidal ∧
      ∀ {X Y : GroupTheoreticalCategory h H ψ p} (f g t : X ⟶ Y) (c : k), t.hom = c • f.hom + g.hom →
        (E.functor.map t).hom = c • (E.functor.map f).hom + (E.functor.map g).hom := by
  let := gaugeMonoidal h l e
  let : (changeTwist h l).functor.Additive := ⟨fun {_ _ _ _} => rfl⟩
  exact Bimodule.lift_equivalence k (changeTwist h l) (fun Y => ⟨Y,rfl⟩) _ _
    (gauge_algebra (Set.toFinite _) h l p s e r)

/-- Proposition 2.5 including the tensor equivalence, with the subgroup fixed. -/
theorem adaptation_equivalence (n : IsNormalizedAssociator ω) :
    ∃ (w : G → G → G → kˣ) (hw : IsAssociatorCocycle w)
      (t : IsSubgroupAlgebraCochain w H (fun _ _ => 1)),
      IsNormalizedAssociator w ∧ AssociatorCohomologous ω w ∧
      (∀ (a b : G) (y : H), w a b y = 1) ∧
      ∃ E : GroupTheoreticalCategory h H ψ p ≌ GroupTheoreticalCategory hw H _ t,
        Nonempty E.functor.Monoidal ∧
        ∀ {X Y : GroupTheoreticalCategory h H ψ p} (f g t : X ⟶ Y) (c : k), t.hom = c • f.hom + g.hom →
        (E.functor.map t).hom = c • (E.functor.map f).hom + (E.functor.map g).hom := by
  obtain ⟨w,j,hw,nw,e,a,r⟩ := p.adapted_gauge h n
  have t : IsSubgroupAlgebraCochain w H (fun _ _ => 1) := by
    intro x y z
    simp [a]
  exact ⟨w,hw,t,nw,⟨j,e⟩,a,gauge_equivalence h hw p t e r⟩

end

variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → ℂˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) (P : SubgroupDatum h)

include n in
/-- Theorem 5.1 with an adapting cochain chosen so that δ = 1. -/
theorem exists_gauged :
    ∃ η : G → G → ℂˣ, (∀ (a b : G) (y : P.H), ω a b y = associatorCoboundary η a b y) ∧
      (∀ a b, P.ψ a b * η a b = 1) ∧ Formula h P fun g x s =>
        η (g*x.val) s.val / η s.val (g*x.val) * η (s.val.val*g) (back g s) * η s.val g := by
  obtain ⟨η,e,r,_,_⟩ := P.law.adaptation h n
  refine ⟨η,e,r,?_⟩
  simpa only [mul_one] using gauged h n P η (fun _ => 1) e (by intros; simp [r])

end CatLib.GroupIndicator
