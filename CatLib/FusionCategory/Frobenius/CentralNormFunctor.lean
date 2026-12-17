/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:36:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralNormLift
public import CatLib.FusionCategory.Frobenius.CentralNormSharp

/-! # Norm transfer for a braided lift up to monoidal isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralNorm
open CategoryTheory MonoidalCategory FusionCenter Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {k : Type} [Field k] {D E : Type 1} [Category.{0} D] [Category.{0} E]
    [FusionCategory k D] [FusionCategory k E] {q : PivotalStructure D}
    {p : PivotalStructure E} {w : AbsoluteValue k ℝ≥0}
    {F : D ⥤ E} [F.Monoidal]

variable [BraidedCategory D]

/-- Transport centrality along a monoidal isomorphism of the underlying functors. -/
def CentralLift.transport {G : D ⥤ E} [G.Monoidal] (c : CentralLift (k := k) G)
    (e : G ≅ F) [e.hom.IsMonoidal] : CentralLift (k := k) F where
  half A := TensorIdentityAut.transportHalfBraiding (c.half A) (e.app A)
  braid A B := by
    apply (cancel_epi (e.hom.app A ⊗ₘ e.hom.app B)).mp
    rw [← NatTrans.IsMonoidal.tensor_assoc, ← e.hom.naturality,
      ← Category.assoc, c.braid, Category.assoc, NatTrans.IsMonoidal.tensor]
    simp only [TensorIdentityAut.transportHalfBraiding, Iso.trans_hom, whiskerRightIso_hom,
      Iso.symm_hom, whiskerLeftIso_hom, MonoidalCategory.tensorHom_def, Category.assoc,
      Iso.app_inv, Iso.app_hom]
    rw [whisker_exchange_assoc (e.inv.app A) (e.hom.app B), ← comp_whiskerRight_assoc,
      Iso.hom_inv_id_app, id_whiskerRight, Category.id_comp, (c.half A).naturality_assoc]

local notation "T" => SourceMark.tags (dual (k := k) F)

/-- Proposition 6.1 with the lift specified as an actual braided functor into
the center and a monoidal comparison. The same constant works on all word
presentations and on all their full morphism spaces. -/
theorem proposition61_of_braided [IsAlgClosed k] [F.Additive] [F.Linear k]
    (hw : IsNonarchimedean w) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (hf : PreservesPivot F q p)
    (H : D ⥤ Center E) [H.Braided] (e : H ⋙ Center.forget E ≅ F) [e.hom.IsMonoidal]
    {r : Sizes D} (h : Hypotheses q w r) :
    ∃ s : WordNormBounds ((T).pivot p) (T).Word, Estimates p w F r s ∧
      ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ {X Y}, (T).Word X → (T).Word Y → ∀ f : X ⟶ Y,
        sharp w s f ≤ s.size f ∧ s.size f ≤ K * sharp w s f := by
  obtain ⟨s,hs⟩ := proposition61 hw hc hr hf ((ofBraided (k := k) H).transport e) h
  exact ⟨s,hs,hs.dual_bounds⟩

end CatLib.Frobenius.CentralNorm
