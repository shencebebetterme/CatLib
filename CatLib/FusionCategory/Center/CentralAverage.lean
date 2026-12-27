/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:18:40 +08:00
-/
module

public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.FusionCategory.Center.TransferIrreducibles
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # The central part of a functional

The transfer basis of the induced unit detects the common eigenspace for the
dimension character. Its vectors are exactly the morphisms to the unit in
the Drinfeld center. This gives the unnormalised averaging map used in the
positivity argument of Etingof, Nikshych and Ostrik, Theorem 4.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Category MonoidalCategory Limits CharacterProjector
attribute [local instance] centerRigid fusionCategory_center Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "U" => centralInductionObj ℂ (𝟙_ C)

def functionalEquiv (Z : Center C) : (Z ⟶ U) ≃ₗ[ℂ] (Z.1 ⟶ 𝟙_ C) :=
  adjointHomLinearEquiv ℂ (inductionAdjunction (C := C) ℂ).2 Z (𝟙_ C)

theorem functionalEquiv_natural {Z W : Center C} (g : Z ⟶ W) (s : W ⟶ U) :
    functionalEquiv Z (g ≫ s) = g.f ≫ functionalEquiv W s :=
  Category.assoc _ _ _

variable (p : PivotalStructure C)
theorem functionalEquiv_transfer (Z : Center C) (X : C) (s : Z ⟶ U) :
    functionalEquiv Z (s ≫ transferEnd ℂ p X) = transfer p X Z (functionalEquiv Z s) := by
  let v := (inductionAdjunction (C := C) ℂ).2.counit.app (𝟙_ C)
  have t : functionalEquiv U (transferEnd ℂ p X) = transfer p X U v := transferEnd_counit ℂ p X
  rw [functionalEquiv_natural, t, ← transfer_precomp]
  rfl

section
open InducedUnit GrothendieckRing
attribute [local instance] FusionCategory.center

/-- The action of the Grothendieck ring by closed strands on the multiplicity
space of the unit. Transport across the induction adjunction preserves multiplication. -/
def functionalAction (Z : Center C) :
    GrothendieckRing C →+* Module.End ℂ (Z.1 ⟶ 𝟙_ C) :=
  (functionalEquiv Z).conjRingEquiv.toRingHom.comp (transferRepresentation p Z)

theorem functionalAction_of (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) (X : C) :
    functionalAction p Z (of X) f = transfer p X Z f := by
  change functionalEquiv Z (transferRepresentation p Z (of X) ((functionalEquiv Z).symm f)) = _
  rw [transferRepresentation_of,functionalEquiv_transfer,LinearEquiv.apply_symm_apply]

end

omit [Fintype (SimpleClass C)] in
theorem transfer_central {Z : Center C} (f : Z ⟶ 𝟙_ (Center C)) (X : C) :
    transfer p X Z f.f = pivotalDimension ℂ p X • f.f := by
  have e : (Z.2.β X).hom ≫ X ◁ f.f ≫ (ρ_ X).hom = f.f ▷ X ≫ (λ_ X).hom := by
    rw [← Category.assoc, ← f.comm, Center.tensorUnit_β]
    simp
  have t : η_ X (Xᘁ) ≫ pivotalCap p X = pivotalDimension ℂ p X • 𝟙 _ :=
    quantumDimension_asHom ℂ (p.iso.hom.app X)
  rw [transfer,e,closeStrand_precomp]
  have b : closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (λ_ X).hom =
      η_ X (Xᘁ) ≫ pivotalCap p X := by unfold closeStrand; monoidal
  erw [b,t,Linear.comp_smul,comp_id]

theorem central_of_transfer (Z : Center C) (s : Z ⟶ U)
    (hs : ∀ i : I, s ≫ transferEnd ℂ p i.rep = pivotalDimension ℂ p i.rep • s) :
    ∃ g : Z ⟶ 𝟙_ (Center C), g.f = functionalEquiv Z s := by
  let A := 𝟙_ (Center C)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let : Simple A := FusionCategory.simpleUnit ℂ
  let u := (functionalEquiv A).symm (𝟙 (𝟙_ C))
  have fixed : functionalEquiv A u = 𝟙 (𝟙_ C) := (functionalEquiv A).apply_symm_apply _
  have nu : u ≠ 0 := fun h => id_nonzero (𝟙_ C) (by rw [← fixed,h,map_zero])
  obtain ⟨v,hv⟩ := IsFiniteSemisimple.simple_map_retract
    (IsMultifusionCategory.semisimple (k := ℂ) U) nu
  let t := v ≫ u
  have acts (W : Center C) (w : W ⟶ U)
      (h : ∀ i : I, w ≫ transferEnd ℂ p i.rep = pivotalDimension ℂ p i.rep • w) :
      w ≫ t = (∑ i : I, (InducedUnit.transferBasis p).repr t i * pivotalDimension ℂ p i.rep) • w := by
    conv_lhs => rw [← (InducedUnit.transferBasis p).sum_repr t]
    simp only [InducedUnit.transferBasis_apply, Preadditive.comp_sum, Linear.comp_smul, h,
      smul_smul, Finset.sum_smul]
  have hu : ∀ i : I, u ≫ transferEnd ℂ p i.rep = pivotalDimension ℂ p i.rep • u := by
    intro i
    apply (functionalEquiv A).injective
    rw [map_smul, functionalEquiv_transfer, fixed]
    exact transfer_central p (𝟙 A) i.rep
  have eq := acts A u hu
  rw [show u ≫ t = u by dsimp only [t]; rw [← assoc,hv,id_comp]] at eq
  have one := (smul_left_injective ℂ nu) (eq.symm.trans (one_smul ℂ u).symm)
  have st := acts Z s hs
  rw [one,one_smul] at st
  refine ⟨s ≫ v, ?_⟩
  have k := functionalEquiv_natural (s ≫ v) u
  erw [assoc,st,fixed,comp_id] at k
  exact k.symm

/-- The unnormalised sum of loops with positive dimension weights. -/
def functionalAverage (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : Z.1 ⟶ 𝟙_ C :=
  ∑ i : I, (fusionFPDim ℂ i.rep : ℂ) • transfer p i.rep Z f

/-- For the positive pivot the average is the underlying map of a central functional. -/
theorem functionalAverage_central (hp : ∀ i : I, pivotalDimension ℂ p i.rep =
    (fusionFPDim ℂ i.rep : ℂ)) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    ∃ g : Z ⟶ 𝟙_ (Center C), g.f = functionalAverage p Z f := by
  let χ := Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ)
  let s := (functionalEquiv Z).symm f
  have val (X : C) : χ (GrothendieckRing.of X) = (fusionFPDim ℂ X : ℂ) :=
    congrArg Complex.ofReal (fusionFPCharacter_of ℂ X)
  have eq : functionalAverage p Z f = functionalEquiv Z (s ≫ transferSum p χ) := by
    simp only [transferSum, Preadditive.comp_sum, map_sum, map_smul, Linear.comp_smul, val,
      functionalEquiv_transfer, s, LinearEquiv.apply_symm_apply, functionalAverage]
  rw [eq]
  apply central_of_transfer p
  intro i
  rw [assoc,transferSum_comp_dual,val,fusionFPDim_dual_rep,Linear.comp_smul,hp]

end CatLib.FusionCenter
