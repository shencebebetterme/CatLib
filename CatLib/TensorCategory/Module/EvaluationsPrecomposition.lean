/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:14:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeDeligneEvaluation
public import CatLib.TensorCategory.Module.BalancedPrecomposition

/-! # Transport of the evaluation formula along a fully faithful module functor -/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.Evaluations
open CategoryTheory MonoidalCategory Functor.LaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false

variable {D M M' N N' P : Type*} [Category* D] [MonoidalCategory D]
    [Category* M] [Category* M'] [Category* N] [Category* N'] [Category* P]
    [MonoidalRightAction D M] [MonoidalRightAction D M'] [MonoidalLeftAction D N] [MonoidalLeftAction D N']
    {B : BalancedBifunctor D M N P}

/-- Pull evaluations back in both variables. Full faithfulness
lifts the evaluation arrows and reflects the required factorizations. -/
def precompose (w : B.Evaluations) (F : M' ⥤ M) [F.RightLinear D] [F.Full] [F.Faithful]
    (G : N' ⥤ N) [G.LeftLinear D] [G.Full] [G.Faithful] :
    (B.precompose F G).Evaluations := by
  let d (n q : N') := w.hom (G.obj n) (G.obj q)
  let e (n q : N') := G.preimage ((μₗIso G (d n q) n).inv ≫ w.ev (G.obj n) (G.obj q))
  have he (n q : N') : μₗ G (d n q) n ≫ G.map (e n q) = w.ev (G.obj n) (G.obj q) := by
    dsimp only [e]
    rw [G.map_preimage]
    exact (μₗIso G _ _).hom_inv_id_assoc _
  refine ⟨d,e,?_,?_⟩
  · intro n q x g
    obtain ⟨a,ha⟩ := w.factors (μₗ G x n ≫ G.map g)
    refine ⟨a,G.map_injective ?_⟩
    apply (cancel_epi (μₗ G x n)).mp
    rw [G.map_comp,← μₗ_naturality_left_assoc,he]
    exact ha
  · intro m p n q
    let b := (Functor.FullyFaithful.ofFullyFaithful F).homEquiv
      (X := m) (Y := p ⊙ᵣ d n q)
    let c := b.trans (Iso.homCongr (Iso.refl _) (Functor.RightLinear.μᵣIso F p (d n q)).symm)
    have hc := (w.bijective (F.obj m) (F.obj p) (G.obj n) (G.obj q)).comp c.bijective
    have heq : (fun f : m ⟶ p ⊙ᵣ d n q =>
        (B.precompose F G).contract (d n q) f (e n q)) =
        (fun f => B.contract (d n q) (c f) (w.ev (G.obj n) (G.obj q))) := by
      funext f
      rw [precompose_contract,he]
      change _ = B.contract _ (𝟙 _ ≫ F.map f ≫ (Functor.RightLinear.μᵣIso F p (d n q)).inv) _
      rw [Category.id_comp]
    rw [heq]
    exact hc

end CatLib.BalancedBifunctor.Evaluations
