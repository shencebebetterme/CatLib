/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:38:12 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.Models.GradedVec.Twist.Cohomology
public import CatLib.Models.GradedVec.Twist.GaugeConverse

/-! # Pointed models with fixed grading labels

With the lines k_g labeled by G, k-linear tensor equivalence classes of Vec_G^ω
are classified by H³(G,kˣ). See EGNO, §2.6.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] {ω η : G → G → G → kˣ}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

/-- A k-linear functor on cocycle twists that fixes the isomorphism class of each
homogeneous line is naturally isomorphic to the identity on graded vector spaces. -/
theorem iso_changeTwist_of_preserves_lines
    (F : TwistedGradedVec ω hω ⥤ TwistedGradedVec η hη) [F.Additive] [F.Linear k]
    (preserves : ∀ a : G, Nonempty (F.obj (line k a) ≅ line k a)) :
    Nonempty (F ≅ (changeTwist hω hη).functor) := by
  let split : IsSplit k (TwistedGradedVec ω hω) := by
    intro X hX
    obtain ⟨a, ⟨q⟩⟩ := @line_iso_simple k _ G X hX
    exact bijective_algebraMap_end_of_iso q (line_scalars k a)
  let ss : ∀ X : TwistedGradedVec ω hω, IsFiniteSemisimple X := GradedVec.semisimple k
  let : (changeTwist hω hη).functor.Additive := inferInstanceAs (𝟭 (GradedVec k G)).Additive
  refine ⟨Semisimple.isoOfSimpleComponents k split ss F (changeTwist hω hη).functor (fun i => ?_)⟩
  let p := @line_iso_simple k _ G i.rep i.simple_rep
  let q := p.choose_spec.some
  exact F.mapIso q.symm ≪≫ (preserves p.choose).some ≪≫ q

/-- For fixed grading labels, [ω] = [η] in H³(G,kˣ) exactly when there is a
k-linear tensor equivalence Vec_G^ω ≃⊗ Vec_G^η taking each k_g to k_g up to isomorphism. -/
theorem equivalent_preserving_lines_iff :
    (∃ e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη, e.functor.Linear k ∧
      Nonempty e.functor.Monoidal ∧ ∀ a : G, Nonempty (e.functor.obj (line k a) ≅ line k a)) ↔
      hω.cohomologyClass = hη.cohomologyClass := by
  rw [hω.cohomologyClass_eq_iff hη, ← changeTwist_monoidal_iff hω hη]
  constructor
  · rintro ⟨e, lin, ⟨m⟩, h⟩
    let := Functor.additive_of_preserves_binary_products e.functor
    obtain ⟨q⟩ := iso_changeTwist_of_preserves_lines hω hη e.functor h
    exact ⟨Functor.Monoidal.transport q⟩
  · intro h
    exact ⟨changeTwist hω hη, inferInstance, h, fun _ => ⟨Iso.refl _⟩⟩

end CatLib.TwistedGradedVec
