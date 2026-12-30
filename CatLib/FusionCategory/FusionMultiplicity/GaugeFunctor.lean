/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:42:50 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.LineTransport
public import CatLib.FusionCategory.Frobenius.SlotBasis

/-! # The vertex matrices of an actual gauge equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Recoupling
open CategoryTheory MonoidalCategory CatLib.Recoupling VertexGauge
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M} (P : N.Recoupling k)

theorem carries_of_fixed (u : N.VertexGauge k) (h : u • P = P) :
    ∃ (E : P.Space ≌ P.Space) (_ : E.functor.Monoidal) (_ : E.functor.Linear k),
      P.Carries E.functor id (fun a b c => (N.vertexAction k a b c u).val) := by
  suffices ∀ Q : N.Recoupling k, u⁻¹ • P = Q →
      ∃ (E : P.Space ≌ Q.Space) (_ : E.functor.Monoidal) (_ : E.functor.Linear k)
        (j : ∀ a, E.functor.obj (P.simpleLine a) ≅ Q.simpleLine a),
        ∀ a b c i, mapVertex E.functor (j a) (j b) (j c) (P.slotVertex a b c i) =
          ∑ l, (N.vertexAction k a b c u).val i l • Q.slotVertex a b c l from
    this P (inv_smul_eq_iff.mpr h.symm)
  rintro _ rfl
  refine ⟨equivalence u⁻¹ P,inferInstance,inferInstance,fun _ => Iso.refl _,?_⟩
  intro a b c i
  change 𝟙 _ ≫ N.slotVertex k a b c i ≫
    tensorator u⁻¹⁻¹ (GradedVec.line k a) (GradedVec.line k b) ≫
      N.tensorHom (𝟙 _) (𝟙 _) = ∑ l, (N.vertexAction k a b c u).val i l • N.slotVertex k a b c l
  rw [inv_inv,N.tensorHom_id,Category.comp_id,Category.id_comp,slotVertex_tensorator]

end CatLib.FusionMultiplicity.Rules.Recoupling
