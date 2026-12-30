/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:15:47 +08:00
-/
module

public import CatLib.FusionCategory.BimoduleLinear
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Grading.GaloisDegreeSimple
public import CatLib.FusionCategory.Grading.GaloisDegreeTensor
public import CatLib.CategoryTheory.Semisimple.SimpleTransformations

/-! # The grading attached to a central Galois algebra -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite tensorByBimodule ModuleFunctor
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (A : Mon C) [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))

namespace GaloisAlgebra
open Limits CentralMonObj FusionGrading Bimodule
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 900000

variable {G : Type*} [Group G] [Finite G] [CentralMonObj A.X]
    (ρ : G →* End A) [IsIso (canonicalMap A ρ)] (central : IsCentralAction A ρ)

local notation "D" => Bimod A A

include central in
/-- A central Galois algebra gives a faithful group grading on its
Morita dual. The neutral category consists precisely of the bimodules
whose left action is the one prescribed by the central structure. -/
theorem exists_faithful_grading :
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    letI := (bimoduleFusion k A sep irr).monoidalPreadditive
    letI := SimpleClass.fintype k D
    ∃ δ : FusionGrading k D G, δ.IsFaithful ∧
      ∀ g M, δ.component k D g M ↔ IsDegree A ρ g M := by
  let := bimoduleFusion k A sep irr
  let := (bimoduleFusion k A sep irr).rigid
  let := (bimoduleFusion k A sep irr).monoidalPreadditive
  let := SimpleClass.fintype k D
  let (M : D) : Projective M := FusionCategory.projective k _
  let (M : D) : Injective M := injective_of_projective M
  have charge (i : SimpleClass D) := exists_degree A ρ sep central i.rep
  let d (i : SimpleClass D) := (charge i).choose
  have hd (i : SimpleClass D) : IsDegree A ρ (d i) i.rep := (charge i).choose_spec
  have degree {i : SimpleClass D} {M : D} {g : G} (f : i.rep ⟶ M) (nz : f ≠ 0)
      (h : IsDegree A ρ g M) : d i = g := by
    let := mono_of_nonzero_from_simple nz
    let r := Injective.factorThru (𝟙 i.rep) f
    have hr : f.hom ≫ r.hom = 𝟙 i.rep.X := congrArg Bimod.Hom.hom
      (Injective.comp_factorThru (𝟙 i.rep) f)
    let : Mono f.hom := mono_of_mono_fac hr
    exact degree_unique A ρ sep i.rep (hd i) (h.of_mono f)
  let δ : FusionGrading k D G := {
    degree := d
    mul_degree := fun i j l nz => by
      obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp nz
      exact degree f hf ((hd i).tensor central (hd j)) }
  refine ⟨δ, ?_, fun g M => ⟨fun h => ?_, fun h i ⟨f,hf⟩ => degree f hf h⟩⟩
  · intro g
    let M := homogeneousBimod A ρ central g (RightModules.regular A.X)
    have nz : ¬ IsZero M := by
      intro z
      let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
      apply id_nonzero (𝟙_ D)
      apply Bimod.hom_ext
      rw [Bimod.id_hom',bimod_zero_hom]
      have r := congrArg Bimod.Hom.hom (z.eq_of_src (𝟙 M) 0)
      rw [Bimod.id_hom',bimod_zero_hom] at r
      exact r
    obtain ⟨S,s,f,m⟩ := (LocallyFinite.finite_length (k := k) _).exists_simple_mono nz
    let i := SimpleClass.of S
    let j := (SimpleClass.repOfIso S).hom ≫ f
    exact ⟨i, degree j (fun z => Simple.not_isZero _ (IsZero.of_mono_eq_zero j z))
      (degree_homogeneousBimod A ρ central g (RightModules.regular A.X))⟩
  · let := bimoduleForgetAdditive k A sep irr
    apply Semisimple.map_ext_simple (Bimod.forget A (B := A) ⋙ tensorLeft A.X)
      (IsMultifusionCategory.semisimple (k := k) M)
    intro i f
    by_cases z : f = 0
    · simp [z]
    have t : IsDegree A ρ g i.rep := (show d i = g from h i ⟨f,z⟩) ▸ hd i
    unfold IsDegree at t
    change A.X ◁ f.hom ≫ M.actLeft = A.X ◁ f.hom ≫ _
    rw [← f.left_act_hom,t,HalfBraiding.naturality_assoc,Category.assoc,Category.assoc,
      f.right_act_hom,whisker_exchange_assoc]

end GaloisAlgebra
end CatLib
