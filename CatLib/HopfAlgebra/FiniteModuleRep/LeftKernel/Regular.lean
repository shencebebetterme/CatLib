/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:52:03 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coinvariants
public import CatLib.HopfAlgebra.HigherIndicators.Index
public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import CatLib.HopfAlgebra.Functions.Basic

/-! # The index of the regular representation and the full central Hopf subalgebra -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory Coalgebra FiniteModuleRep MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe u

section Faithful
variable (k : Type u) {H : Type u} [Field k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] [IsAlgClosed k]
    [Fintype (SimpleClass (FiniteModuleRep k H))]
local instance indexTestRigid : RigidCategory (FiniteModuleRep k H) := rigidCategory (finite_antipode_bijective k H)
local instance indexTestFusion : FusionCategory k (FiniteModuleRep k H) := semisimpleFusion k H
variable (X : FiniteModuleRep k H) (h : Function.Injective X.ρ)
local notation "S" => generated k X
local notation "Q" => quotient k (S)

include h in
theorem faithful_quotient : Function.Bijective (Q) := by
  refine ⟨fun a b e => h ?_, quotient_surjective k (S)⟩
  exact congrArg (action k X) e

include h in
theorem faithful_index [CharZero k] [Nontrivial X.V] : tensorIndex k X = 1 := by
  have one (g : scalars k X) : g = 1 := by
    obtain ⟨z,hz⟩ := g.property
    obtain ⟨a,ha⟩ := quotient_surjective k (S) g.val.val
    rw [← ha,action_quotient] at hz
    have e : a = algebraMap k H z := h (by rw [hz,AlgHom.commutes,Algebra.algebraMap_eq_smul_one])
    have w := g.val.isGroupLikeElem_val.counit_eq_one
    rw [← ha,CoalgHomClass.counit_comp_apply,e,Bialgebra.counit_algebraMap] at w
    apply Subtype.ext
    apply GroupLike.val_injective
    rw [← ha,e,w,map_one,map_one]
    rfl
  let : Subsingleton (scalars k X) := ⟨fun a b => (one a).trans (one b).symm⟩
  rw [← (index k X).2.1]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩

end Faithful

namespace Functions
open scoped FiniteFunctions
variable (k G : Type u) [Field k] [CommGroup G] [Fintype G]
local notation "H" => G → k
local notation "C" => FiniteModuleRep k (G → k)
local notation "R" => regular k (G → k)

theorem flip (a : H) :
    TensorProduct.comm k (H) (H) (comul («R» := k) a) = comul a := by
  apply FiniteFunctions.tensor_ext
  intro x y
  have e (z : (H) ⊗[k] (H)) :
      FiniteDual.pair (FiniteFunctions.ev k x) (FiniteFunctions.ev k y)
        (TensorProduct.comm k (H) (H) z) =
      FiniteDual.pair (FiniteFunctions.ev k y) (FiniteFunctions.ev k x) z := by
    induction z with
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp [hu,hv]
  rw [e,FiniteFunctions.comul_apply,FiniteFunctions.comul_apply,mul_comm]

def swap (X Y : C) : X ⊗ Y ≅ Y ⊗ X := by
  apply isoMk (TensorProduct.comm k X.V Y.V).toModuleIso
  intro a t
  change TensorProduct.comm k X.V Y.V ((tensor X Y).ρ a t) =
    (tensor Y X).ρ a (TensorProduct.comm k X.V Y.V t)
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [TensorProduct.comm_tmul,tensor_ρ_apply_tmul,tensor_ρ_apply_tmul,
      ← TensorProduct.map_comm,flip]

variable [IsAlgClosed k] [CharZero k] [Nontrivial G]
local instance indexTestRigid : RigidCategory (C) := rigidCategory (finite_antipode_bijective k (H))
local instance indexTestFusion : FusionCategory k (C) := semisimpleFusion k (H)
variable [Fintype (SimpleClass (FiniteModuleRep k (G → k)))]
local notation "E" => image k (generated k (R))

/-- Theorem 5.11 in arXiv:1503.04601v1 fails for reducible modules. The
regular module over functions on any nontrivial finite abelian group has
index one. Its Hopf quotient is commutative and has dimension greater than one. -/
theorem counterexample :
    (∀ i j : SimpleClass (C), fusionClassBasis k i * fusionClassBasis k j =
      fusionClassBasis k j * fusionClassBasis k i) ∧
    leftKernel (R) = ⊥ ∧ tensorIndex k (R) = 1 ∧
    (∀ a b : E, Commute a b) ∧ Module.finrank k (E) = Fintype.card G ∧
    tensorIndex k (R) < Module.finrank k (E) := by
  have inj : Function.Injective (R).ρ := fun a b h => by
    simpa using (show a * 1 = b * 1 from DFunLike.congr_fun h (1 : H))
  let e := BialgEquiv.ofBijective (quotient k (generated k (R))) (faithful_quotient k (R) inj)
  have dim : Module.finrank k (E) = Fintype.card G := by
    rw [← e.toLinearEquiv.finrank_eq,Module.finrank_pi]
  let : Nontrivial (R).V := inferInstanceAs (Nontrivial (G → k))
  have idx := faithful_index k (R) inj
  refine ⟨?_,?_,idx,?_,dim,by rw [dim,idx]; exact Fintype.one_lt_card⟩
  · intro i j
    rw [← fusionObjectClass_rep,← fusionObjectClass_rep,← fusionObjectClass_tensor,
      ← fusionObjectClass_tensor]
    exact fusionObjectClass_iso k (swap k G _ _)
  · apply eq_bot_iff.mpr
    intro a h
    refine Algebra.mem_bot.mpr ⟨counit («R» := k) a,?_⟩
    have w := leftKernel.acts h (1 : H)
    rw [regular_ρ_apply,mul_one] at w
    rw [Algebra.algebraMap_eq_smul_one]
    exact w.symm
  · intro a b
    change a * b = b * a
    apply e.symm.injective
    rw [map_mul,map_mul,mul_comm]

end Functions
end CatLib.HopfImage
