/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:43:29 +08:00
-/
import CatLib.TwoCategory.Pointed.Rep.Actions
import CatLib.TwoCategory.Pointed.Rep.Morita
import CatLib.TwoCategory.Pointed.Rep.Recover

/-! # Standalone checks of 2-group actions and subgroup induction -/

noncomputable section
open CategoryTheory MonoidalOpposite
open CatLib CatLib.TwoCategory CatLib.TwoCategory.Pointed
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (hω : IsAssociatorCocycle ω)

section
variable {B : Type u} [CommGroup B] {ρ : G →* MulAut B} {κ : G → G → G → B}
    {hκ : IsTwistedThreeCocycle ρ κ} (M : TwoGroupAction k hκ)

example : Pseudofunctor (MonoidalSingleObj (CategoricalGroupModel ρ κ hκ)ᴹᵒᵖ)
    (TwoVect.{u,u+1} k) := M.deloop

example (g : G) : Bicategory.Equivalence M.toTwoVect M.toTwoVect :=
  M.actEquivalence (CategoricalGroupModel.isCategoricalGroup hκ) ⟨g⟩

end

variable [Finite G]

open CategoryTheory.Pseudofunctor StrongTrans in
example (M N : Pointed.Rep hω) : (M ⟶ N) ≌
    (((scalarAction hω).obj M).deloop ⟶ ((scalarAction hω).obj N).deloop) := by
  let := scalar_onHom hω M N
  exact ((scalarAction hω).mapFunctor M N).asEquivalence.trans
    (WeakAction.onIntertwiners ((scalarAction hω).obj M) ((scalarAction hω).obj N)).asEquivalence

example (M N : Pointed.Rep hω) :
    ((scalarAction hω).mapFunctor M N).IsEquivalence := scalar_onHom hω M N

example (M N : Pointed.Rep (trivialAnomaly k G)) :
    ((groupAction k G).mapFunctor M N).IsEquivalence := group_onHom k G M N

variable [IsAlgClosed k] [CharZero k]
    (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
    (K : Subgroup G) (q : K → K → kˣ) (hq : IsSubgroupAlgebraCochain ω K q)

open CatLib.TwoCategory.Pointed.Rep

example : (G ⧸ H) ≃ SimpleClass (induce hω H ψ hψ) := cosets hω H ψ hψ

example (M : Pointed.Rep hω) : Nonempty (Condensation (induce hω H ψ hψ) M) :=
  condenses hω H ψ hψ M

example (e : Bicategory.Equivalence ((scalarAction hω).obj (induce hω H ψ hψ))
    ((scalarAction hω).obj (induce hω K q hq))) :
    ∃ g : G, K = H.map (MulAut.conj g).toMonoidHom :=
  conjugate hω H ψ hψ K q hq ((scalar_equivalent_iff hω _ _).mpr ⟨e⟩).some

#print axioms WeakAction.deloop
#print axioms WeakAction.onIntertwiners
#print axioms WeakAction.strongRecover
#print axioms WeakAction.actEquivalence
#print axioms Pointed.linesMonoidal
#print axioms Pointed.lineCoefficient
#print axioms Pointed.scalar_equivalent_iff
#print axioms Pointed.group_equivalent_iff
#print axioms ModCat.simple_iff_indecomposable
#print axioms simple_iff
#print axioms simple_induce
#print axioms exists_induction
#print axioms stabilizer
#print axioms cosets
#print axioms rescale
#print axioms conjugate_morita_iff
#print axioms intertwiners
#print axioms loopsMonoidal
#print axioms embedding
#print axioms locallyEquivalent
#print axioms reconstruction
