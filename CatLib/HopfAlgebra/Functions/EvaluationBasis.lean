/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 22:44:39 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Characters
public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual

/-! # The group algebra as the dual of functions, on the evaluation basis -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open Module WithConv MonoidAlgebra QuantumDouble
open scoped Classical RingTheory.LinearMap TensorProduct
attribute [local instance] dualHopfAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable (k G : Type*) [Field k] [Group G] [Finite G]
local notation "H" => G → k
local notation "D" => WithConv (Module.Dual k (G → k))

/-- Evaluation at a point is group-like in the convolution dual. -/
def evaluations : G →* GroupLike k (D) where
  toFun g := ⟨toConv (ev k g),by
    constructor
    · rfl
    · apply (dualPair k (H)).injective
      refine TensorProduct.ext' fun a b => ?_
      rw [dual_comul,dualComul_apply,dualPair_tmul]
      rfl⟩
  map_one' := by
    apply GroupLike.ext
    rfl
  map_mul' g h := by
    apply GroupLike.ext
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    exact (comul_apply a g h).symm.trans (QuantumDouble.pair_comul k (H) (toConv (ev k g)) (toConv (ev k h)) a)

theorem evaluations_injective : Function.Injective (evaluations k G) := by
  intro g h e
  have w := congrArg (fun x : GroupLike k (D) => x.val.ofConv (fun i => if i = g then 1 else 0)) e
  change (if g = g then (1:k) else 0) = (if h = g then 1 else 0) at w
  by_contra n
  simp [Ne.symm n] at w

def evaluationBasis : MonoidAlgebra k G ≃ₐc[k] (D) := by
  let f := liftGroupLikeBialgHom.comp (mapDomainBialgHom k (evaluations k G))
  have inj := (liftGroupLikeBialgHom_injective k (D)).comp
    (MonoidAlgebra.mapDomain_injective (R:=k) (evaluations_injective k G))
  let : FiniteDimensional k (D) := Module.Finite.equiv (WithConv.linearEquiv k (Dual k (H))).symm
  have e : finrank k (MonoidAlgebra k G) = finrank k (D) := by
    let := Fintype.ofFinite G
    rw [finrank_eq_nat_card_basis (MonoidAlgebra.basis _ k),
      (WithConv.linearEquiv k (Module.Dual k (H))).finrank_eq,Subspace.dual_finrank_eq,
      Module.finrank_pi,Nat.card_eq_fintype_card]
  exact BialgEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=f.toLinearMap) e).mp inj⟩

theorem evaluationBasis_apply (g : G) (a : H) :
    (evaluationBasis k G (MonoidAlgebra.of k G g)).ofConv a = a g := by
  change (liftGroupLikeBialgHom (R:=k) (A:=(D))
    (mapDomainBialgHom k (evaluations k G) (MonoidAlgebra.of k G g))).ofConv a = _
  simp [mapDomainBialgHom,liftGroupLikeBialgHom]
  rfl

end CatLib.FiniteFunctions
