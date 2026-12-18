/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:53:30 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.NeutralEmbedding
public import CatLib.FusionCategory.BimoduleLinear

/-! # The free generator of the neutral component -/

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

local notation "ActEq" => Bimodule.actionModuleEquivalence (Alg) (Alg)
local notation "W" => leftActionMonad M (Mon.X (Alg))
local notation "U" => neutralFunctor (hω := hω) (hψ := hψ)
attribute [local instance] regular_simple

/-- The free left module on the regular right module. -/
abbrev neutralFree : D := (ActEq).inverse.obj ((W).free.obj R)
local notation "Z" => neutralFree (hω := hω) (hψ := hψ)

def neutralFreeHom (P : D) : (Z ⟶ P) ≃ₗ[k] (R ⟶ Bimodule.right P) := by
  let : Nonempty (SimpleClass M) := ⟨SimpleClass.of R⟩
  let := bimoduleForgetLinear k (Alg) (separable hω H ψ hψ)
    (semisimple_indecomposable hω H ψ hψ).2
  let : (ActEq).symm.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : (ActEq).symm.functor.Linear k := by
    constructor
    intro X Y f r
    apply Bimod.Hom.ext
    exact ((Bimod.forget (Alg) (B := Alg)).map_smul r ((ActEq).inverse.map f)).symm
  exact (LinearAdjunction.homEquiv k (ActEq).symm.toAdjunction ((W).free.obj R) P).symm.trans
    (LinearAdjunction.homEquiv k (W).adj R ((ActEq).functor.obj P)).symm

theorem neutralFree_mem : (N).property Z := by
  intro i hi
  obtain ⟨f,nz⟩ := hi
  obtain ⟨p,w⟩ := (IsMultifusionCategory.semisimple (k := k) _).simple_map_retract nz
  have ne : p ≠ 0 := fun h => id_nonzero i.rep (by rw [← w,h,comp_zero])
  have t := neutralFreeHom i.rep
  have m : t p ≠ 0 := fun h => ne (t.injective (h.trans t.map_zero.symm))
  obtain ⟨b,e⟩ := ((semisimple_indecomposable hω H ψ hψ).1 _).simple_map_retract m
  let r : Retract R (Bimodule.right i.rep) := ⟨t p,b,e⟩
  apply (degree_iff _ _).mpr
  exact degree_of_retract (r.map (rightModuleMonad (Alg).X).forget)
    ((hasDegree_unit (hω := hω) (hψ := hψ) 1).mpr H.one_mem)

def neutralGenerator : (N).Category := ⟨Z,neutralFree_mem⟩
local notation "Y" => neutralGenerator (hω := hω) (hψ := hψ)

def generatorHom (P : (N).Category) : (Y ⟶ P) ≃ₗ[k] (U).obj P :=
  InducedCategory.homLinearEquiv.trans ((neutralFreeHom P.obj).trans
    (Linear.homCongr k (Iso.refl R) (Bimodule.rightIso (ModuleFunctor.evaluateTensorIso P.obj)).symm))

theorem generatorEnd : Module.finrank k (Y ⟶ Y) = Nat.card H := by
  let := Fintype.ofFinite H
  let V := actionRight T R
  let (a : H) : Simple (L a.val ⊙ₗ R) := by
    let := lineAction_equivalence (hω := hω) (hψ := hψ) a
    exact simple_obj (actionLeft M (L a.val)) R
  obtain ⟨p,hp,off,total⟩ := basis_presentation H hω ψ hψ
  obtain ⟨b,_⟩ := exists_supportedHomBasis k (fun a : H => L a.val ⊙ₗ R)
    (fun a => V.map (j a)) (fun a => V.map (p a))
    (fun a => by rw [← V.map_comp,hp]; exact V.map_id _)
    (fun a c ne => by rw [← V.map_comp,off a c ne,V.map_zero])
    (by simp only [← V.map_comp,← V.map_sum,total]; exact V.map_id _)
    (Set.univ : Set H) (fun _ _ => trivial) (fun a => ((S).e a.val).symm)
  let e : (Y ⟶ Y) ≃ₗ[k] (R ⟶ (Alg).X ⊙ₗ R) :=
    InducedCategory.homLinearEquiv.trans (neutralFreeHom Z)
  erw [e.finrank_eq,Module.finrank_eq_nat_card_basis b,Nat.card_congr (Equiv.Set.univ H)]

end CatLib.GroupTheoreticalCategory
