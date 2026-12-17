/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:38:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Classification
public import CatLib.HopfAlgebra.GroupLikeEmbedding
public import CatLib.HopfAlgebra.QuantumDouble.IntegralDual
public import CatLib.TensorCategory.Tannaka.GroupLikes

/-! # Group algebras from the characters of a commutative dual

A character of the dual Hopf algebra is evaluation at a group-like element.
Over an algebraically closed field of characteristic zero a commutative
dual therefore supplies a whole basis of group-like elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open Module WithConv MonoidAlgebra
open scoped RingTheory.LinearMap CatLib.FiniteFunctions
set_option backward.isDefEq.respectTransparency false
variable (k H : Type*) [Field k] [CharZero k] [IsAlgClosed k] [Ring H] [HopfAlgebra k H]
  [FiniteDimensional k H]
local notation "D" => WithConv (Module.Dual k H)

theorem card_groupLike_of_dual_commute (comm : ∀ a b : D, Commute a b) :
    Nat.card (GroupLike k H) = finrank k H := by
  let : CommRing D := { (inferInstance : Ring D) with mul_comm := fun a b => (comm a b).eq }
  let := QuantumDouble.dualHopfAlgebra k H
  let : FiniteDimensional k D := Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k H)).symm
  let := finite_groupLike k H
  let := Fintype.ofFinite (GroupLike k H)
  apply le_antisymm
  · rw [Nat.card_eq_fintype_card]
    exact linearIndep_groupLikeVal.fintype_card_le_finrank
  have dim := (WithConv.linearEquiv k (Module.Dual k H)).finrank_eq.trans (Subspace.dual_finrank_eq ..)
  rw [← (card_characters k D).trans dim]
  choose g hg eq using fun χ : WithConv (D →ₐ[k] k) => Tannaka.character_groupLike χ.ofConv
  apply Nat.card_le_card_of_injective (fun χ => (⟨g χ,hg χ⟩ : GroupLike k H))
  intro χ ψ h
  exact WithConv.ext (AlgHom.ext fun a => (eq χ a).trans
    ((congrArg a.ofConv (congrArg GroupLike.val h)).trans (eq ψ a).symm))

/-- Group-like basis gives a bialgebra isomorphism with its group algebra. -/
def groupAlgebraEquiv_of_dual_commute (comm : ∀ a b : D, Commute a b) :
    MonoidAlgebra k (GroupLike k H) ≃ₐc[k] H := by
  let := finite_groupLike k H
  let f := liftGroupLikeBialgHom (R := k) (A := H)
  have dim : finrank k (MonoidAlgebra k (GroupLike k H)) = finrank k H :=
    (finrank_eq_nat_card_basis (MonoidAlgebra.basis _ k)).trans (card_groupLike_of_dual_commute k H comm)
  have inj := liftGroupLikeBialgHom_injective k H
  exact BialgEquiv.ofBijective f ⟨inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) dim).mp inj⟩

end CatLib.FiniteFunctions

