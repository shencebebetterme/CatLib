/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:16:03 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.NormalizeBasis

/-! # Projective representations on the fibres of simple labels -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
universe u
variable {k G : Type*} [Field k] [Group G] {α : G → G → kˣ}

namespace ProjectiveRightAction
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (r : ProjectiveRightAction α V) (e : V ≃ₗ[k] W)

/-- Transport the operators with the same multiplier. -/
def transport : ProjectiveRightAction α W where
  act x := e.symm.trans ((r.act x).trans e)
  one w := by simp only [LinearEquiv.trans_apply,r.one,LinearEquiv.apply_symm_apply]
  comp x y w := by
    simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,r.comp,map_smul]

def transportEquiv : IntertwiningEquiv r (r.transport e) where
  equiv := e
  comm x v := by simp only [transport, LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]

end ProjectiveRightAction

namespace ProjectiveEndBasis
variable {C : Type*} [Category* C] [Abelian C] [Linear k C] {P : C}
  (b : ProjectiveEndBasis P α) {I : Type*} (e : I ≃ SimpleClass C)
  (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  (t : ∀ i, (P ⟶ (e i).rep) ≃ₗ[k] V i)
attribute [local instance] Abelian.hasFiniteBiproducts

include b t in
/-- A relabelling of simples and a linear identification of each represented
space with its fibre give the classification on the actual fibres. -/
theorem classify_fibers (ss : IsFiniteSemisimple P) (proj : ∀ X : C, Simple X → Projective X) :
    ∃ r : ∀ i, ProjectiveRightAction α (V i),
      (∀ i, (r i).Irreducible ↔ Nontrivial (V i)) ∧
      ∀ (W : Type u) [AddCommGroup W] [Module k W] (s : ProjectiveRightAction α W),
        s.Irreducible → ∃! i, Nonempty ((r i).IntertwiningEquiv s) := by
  let r i := (b.representation (e i).rep).transport (t i)
  let d (i : I) := (b.representation (e i).rep).transportEquiv (t i)
  refine ⟨r, fun i => ⟨fun h => h.1,fun nz => ?_⟩,?_⟩
  · let := proj (e i).rep inferInstance
    exact (d i).symm.irreducible (b.irreducible ((t i).toEquiv.nontrivial_congr.mpr nz))
  intro W _ _ s irr
  obtain ⟨j,hj,uniq⟩ := b.existsUnique_label s ss proj irr
  obtain ⟨i,rfl⟩ := e.surjective j
  exact ⟨i,⟨(d i).symm.trans hj.some⟩,fun l hl =>
    e.injective (uniq (e l) ⟨(d l).trans hl.some⟩)⟩

end ProjectiveEndBasis
end CatLib
