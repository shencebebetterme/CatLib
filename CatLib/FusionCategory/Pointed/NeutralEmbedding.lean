/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:51:17 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NeutralSupport

/-! # A tensor embedding of the neutral component into subgroup representations -/

@[expose] public section
noncomputable section
namespace CatLib.GroupTheoreticalCategory
open CategoryTheory MonoidalCategory Limits GradedVec.SubgroupAlgebra MonObj
open DoubleCosetSupport MonoidalLeftAction
open scoped Classical MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {hω : IsAssociatorCocycle ω} {H : Subgroup G} {ψ : H → H → kˣ}
  {hψ : IsSubgroupAlgebraCochain ω H ψ}
local notation "T" => TwistedGradedVec ω hω
local notation "Alg" => algebra H (Set.toFinite _) ψ hψ hω
local notation "D" => GroupTheoreticalCategory hω H ψ hψ
local notation "L" => TwistedGradedVec.homogeneousLine ω hω
local notation "q" => DoubleCoset.mk H H
local notation "M" => RightModules (Mon.X (algebra H (Set.toFinite _) ψ hψ hω))
local notation "R" => Bimodule.right (Bimod.regular (algebra H (Set.toFinite _) ψ hψ hω))
local notation "j" => basisInclusion (k := k) H (Set.toFinite _)

variable [IsAlgClosed k] [CharZero k]
local notation "N" => neutralClasses (hω := hω) (hψ := hψ)
local notation "S" => regularStabilizer (hω := hω) (hψ := hψ)
local notation "E" => tensorByBimodule.bimoduleEquivalence k (Alg) (Alg)
set_option quotPrecheck false
local notation "J" => (neutralClasses (hω := hω) (hψ := hψ)).property.ι ⋙
  (tensorByBimodule.bimoduleEquivalence k (Alg) (Alg)).functor

local instance regular_simple : Simple R := simple_regular H (Set.toFinite _) ψ hω hψ

theorem evaluation_copies (P : (N).Category) :
    Semisimple.Copies R (((J).obj P).obj.toFunctor.obj R) := by
  let e := Bimodule.rightIso (ModuleFunctor.evaluateTensorIso P.obj)
  obtain ⟨n,p,i,total⟩ := neutral_copies P
  refine ⟨n,fun a => e.hom ≫ p a,fun a => i a ≫ e.inv,?_⟩
  simp only [Category.assoc,← Preadditive.comp_sum]
  simp_rw [← Category.assoc (p _) (i _) e.inv]
  rw [← Preadditive.sum_comp,total,Category.id_comp,Iso.hom_inv_id]

/-- The vector space of the representation is the multiplicity space of
the regular right module in the underlying right module of P. -/
def neutralFunctor : (N).Category ⥤ FDRep k H := (J) ⋙ (S).functor k
local notation "U" => neutralFunctor (hω := hω) (hψ := hψ)

instance neutral_monoidal [Fintype (SimpleClass D)] : (U).Monoidal := (S).monoidal k (J) evaluation_copies

theorem neutral_embedding : (U).Full ∧ (U).Faithful := by
  let := Fintype.ofFinite H
  obtain ⟨p,_,_,total⟩ := basis_presentation H hω ψ hψ
  exact (S).full_faithful k (fun a => j a) (fun a => rfl) p total (J) evaluation_copies

instance neutral_full : (U).Full := neutral_embedding.1
instance neutral_faithful : (U).Faithful := neutral_embedding.2

instance neutral_additive : (U).Additive := by
  let : (E).functor.Additive := Functor.additive_of_preserves_binary_products _
  unfold neutralFunctor
  infer_instance

instance neutral_linear : (U).Linear k := by
  let : Nonempty (SimpleClass M) := ⟨SimpleClass.of R⟩
  let := DualModuleCategory.algebraModuleFusion k (Alg) (separable hω H ψ hψ) (semisimple_indecomposable hω H ψ hψ).2
  let := FusionCategory.reverseTensor (C := DualModuleCategory T M k) (k := k)
  let e := bimoduleDualReverseEquivalence k (Alg)
  let : (E).functor.Linear k := by
    constructor
    intro P Q f r
    let := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
    let := e.fullyFaithfulFunctor.additive_ofFullyFaithful
    let := linearOfFullyFaithful k e.functor e.fullyFaithfulFunctor
    let := linearFunctor_ofFullyFaithful k e.functor e.fullyFaithfulFunctor
    exact congrArg (fun t : e.functor.obj P ⟶ e.functor.obj Q => t.unmop.unmop)
      (e.functor.map_smul r f)
  unfold neutralFunctor
  infer_instance

end CatLib.GroupTheoreticalCategory
