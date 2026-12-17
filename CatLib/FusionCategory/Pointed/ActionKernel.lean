/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:26:51 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CentralLineMap
public import CatLib.FusionCategory.Pointed.EquivalenceCriterion
public import CatLib.FusionCategory.Center.DominantMorita
public import CatLib.TensorCategory.Module.BraidedInductionExact

/-! # The kernel of the central action on a transitive graded module -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec.SubgroupDatum
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits GradedVec.SubgroupAlgebra
  DualModuleCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} (P : SubgroupDatum h) [IsAlgClosed k] [CharZero k]
local notation "T" => TwistedGradedVec ω h
local notation "M" => RightModules (Mon.X P.alg)
local notation "D" => DualModuleCategory T M k
local notation "J" => centerAction T M k ⋙ Center.forget D
local instance linearModule : LinearModuleCategory (TwistedGradedVec ω h) (RightModules P.alg.X) k :=
  RightModules.linearModuleCategory k P.alg.X
local instance (X : T) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance : FiniteAbelianCategory k (M) := RightModules.finiteAbelian k P.alg
local instance : Nonempty (SimpleClass (M)) := by
  let := P.regular_simple
  exact ⟨SimpleClass.of (RightModules.regular P.alg.X)⟩

theorem centralAction_iff (Z : CentralLine h) :
    Nonempty ((J).obj Z.obj ≅ 𝟙_ D) ↔ Z.z ∈ P.H ∧ ∀ y ∈ P.H, P.pairing Z.z y = Z.c y := by
  have s := semisimple_indecomposable h P.H P.ψ P.law
  let := DualModuleCategory.fusion (C := T) («M» := M) k s.1 s.2
  let := (DualModuleCategory.fusion (C := T) («M» := M) k s.1 s.2).rigid
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  let : Simple ((J).obj Z.obj) := (Z.invertible.map (J)).simple
  let e := (FullCenter.familyEquiv (A := P.alg.X) (Z := Z.obj)).trans
    (ModuleCentralFamily.dualHomEquiv k M Z.obj)
  rw [← P.centralMap_nontrivial_iff Z]
  constructor
  · rintro ⟨i⟩
    let : Nontrivial ((J).obj Z.obj ⟶ 𝟙_ D) := ⟨i.hom,0,(isIso_iff_nonzero _).mp i.isIso_hom⟩
    exact @Function.Injective.nontrivial _ _ (by exact ‹Nontrivial ((J).obj Z.obj ⟶ 𝟙_ D)›) _ e.symm.injective
  · intro n
    let : Nontrivial ((J).obj Z.obj ⟶ 𝟙_ D) := e.injective.nontrivial
    obtain ⟨f,hf⟩ := exists_ne (0 : (J).obj Z.obj ⟶ 𝟙_ D)
    let := isIso_of_hom_simple hf
    exact ⟨asIso f⟩

theorem induction_equivalence_iff [BraidedCategory (TwistedGradedVec ω h)] :
    (positiveInduction k T M).IsEquivalence ↔
      ∀ x : G, Nonempty ((positiveInduction k T M).obj (GradedVec.line k x) ≅ 𝟙_ D) → x = 1 := by
  have s := semisimple_indecomposable h P.H P.ψ P.law
  let := DualModuleCategory.fusion (C := T) («M» := M) k s.1 s.2
  let := (DualModuleCategory.fusion (C := T) («M» := M) k s.1 s.2).rigid
  have r := pointed_equivalence_iff k (positiveInduction k T M) (pointed ω h)
    (DualModuleCategory.globalFPDim (C := T) («M» := M) k s.1 s.2)
  refine r.trans ?_
  constructor
  · intro ker x i
    apply (degreeClasses h).injective
    obtain ⟨e⟩ := ker (GradedVec.line k x) (GradedVec.simple_line k x) i
    exact SimpleClass.of_eq_iff.mpr ⟨e ≪≫ (lineUnitIso ω h).symm⟩
  · rintro ker X hx ⟨e⟩
    obtain ⟨x,⟨i⟩⟩ := GradedVec.line_iso_simple k X
    have eq := ker x ⟨(positiveInduction k T M).mapIso i ≪≫ e⟩
    subst x
    exact ⟨i.symm ≪≫ lineUnitIso ω h⟩

end CatLib.TwistedGradedVec.SubgroupDatum
