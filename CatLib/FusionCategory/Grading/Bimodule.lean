/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:09:54 +08:00
-/
module

public import CatLib.FusionCategory.BimoduleMorita
public import CatLib.FusionCategory.Grading.Adjoint
public import CatLib.FusionCategory.Grading.BimoduleProjector
public import CatLib.FusionCategory.Grading.BimoduleSupport
public import CatLib.TensorCategory.Extension.Homogeneous

/-! # Grading the Morita dual by a neutral algebra

For EGNO Lemma 9.8.3, the relative tensor product multiplies degrees since
its carrier is a quotient of the ordinary tensor product. Free bimodules
show that the new grading still realizes every degree of the old one.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [Group G] (γ : FusionGrading k C G)
    {A : Mon C} [Nonempty (SimpleClass (RightModules A.X))]
    (sep : IsSeparableAlgebraObject A.X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules A.X))
    (neutral : γ.component k C 1 A.X)

local notation "D" => Bimod A A

include neutral in
/-- The induced grading on A-bimodules. Every component is described by
the degree of its underlying object in the original category. -/
theorem exists_bimodule_grading :
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    letI := (bimoduleFusion k A sep irr).monoidalPreadditive
    letI := SimpleClass.fintype k D
    ∃ δ : FusionGrading k D G, ∀ g M, δ.component k D g M ↔ γ.component k C g M.X := by
  let := bimoduleFusion k A sep irr
  let := (bimoduleFusion k A sep irr).rigid
  let := (bimoduleFusion k A sep irr).monoidalPreadditive
  let := SimpleClass.fintype k D
  have charge (i : SimpleClass D) := γ.existsUnique_component_of_simple_bimod neutral neutral i.rep
  let d (i : SimpleClass D) := (charge i).exists.choose
  have hd (i : SimpleClass D) : γ.component k C (d i) i.rep.X := (charge i).exists.choose_spec
  have degree {i : SimpleClass D} {M : D} {g : G} (f : i.rep ⟶ M) (nz : f ≠ 0)
      (h : γ.component k C g M.X) : d i = g := by
    by_contra ne
    apply nz
    apply Bimod.hom_ext
    rw [bimod_zero_hom]
    exact γ.hom_eq_zero_of_ne (hd i) h ne f.hom
  let δ : FusionGrading k D G := {
    degree := d
    mul_degree := fun i j l nz => by
      obtain ⟨f,hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp nz
      exact degree f hf (γ.tensorBimod_support i.rep j.rep (hd i) (hd j)) }
  refine ⟨δ, fun g M => ⟨fun h => ?_, fun h i ⟨f,hf⟩ => degree f hf h⟩⟩
  let p := γ.bimodDegreeProjector neutral neutral g
  have fix : p.app M = 𝟙 M := by
    apply hom_ext_from_simple k
    intro i f
    by_cases zero : f = 0
    · simp [zero]
    have dg : d i = g := h i ⟨f,zero⟩
    have e : p.app i.rep = 𝟙 i.rep := by
      apply Bimod.hom_ext
      exact (γ.degreeProjector_of_component (hd i) g).trans (ite_eq_left dg)
    change i.rep ⟶ M at f
    refine (p.naturality f).trans ?_
    change p.app i.rep ≫ f = f ≫ 𝟙 M
    rw [e]
    exact (Category.id_comp f).trans (Category.comp_id f).symm
  have fix' : (γ.degreeProjector g).app M.X = 𝟙 M.X := congrArg Bimod.Hom.hom fix
  intro i occ
  obtain ⟨f, nz⟩ := occ
  by_contra ne
  have projection := comp_simpleSupportProjector (k := k) (fun j => γ.degree j = g) i f
  change f ≫ (γ.degreeProjector g).app M.X = _ at projection
  exact nz (by simpa [fix',ne] using projection)

include neutral in
/-- The actual Morita dual determined by a neutral algebra carries a
faithful grading, whose neutral component consists of bimodules in C₁. -/
theorem exists_faithful_bimodule_grading (faithful : γ.IsFaithful) :
    letI := bimoduleFusion k A sep irr
    letI := (bimoduleFusion k A sep irr).rigid
    letI := (bimoduleFusion k A sep irr).monoidalPreadditive
    letI := SimpleClass.fintype k D
    ∃ δ : FusionGrading k D G, δ.IsFaithful ∧
      ∀ g M, δ.component k D g M ↔ γ.component k C g M.X := by
  let := bimoduleFusion k A sep irr
  let := (bimoduleFusion k A sep irr).rigid
  let := (bimoduleFusion k A sep irr).monoidalPreadditive
  let := SimpleClass.fintype k D
  obtain ⟨δ, component⟩ := γ.exists_bimodule_grading sep irr neutral
  refine ⟨δ, ?_, component⟩
  intro g
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit k
  have a : ¬ IsZero A.X := by
    intro z
    apply id_nonzero (𝟙_ D)
    apply Bimod.hom_ext
    exact z.eq_of_src _ _
  obtain ⟨M,hm,nm⟩ := γ.exists_bimodule_in_degree A A neutral neutral a a (faithful g)
  by_contra missing
  have zero : 𝟙 M = 0 := by
    apply hom_ext_from_simple k
    intro i f
    have z : f = 0 := by
      by_contra nz
      exact missing ⟨i, (component g M).mpr hm i ⟨f,nz⟩⟩
    simp [z]
  apply nm
  rw [IsZero.iff_id_eq_zero]
  have e := congrArg Bimod.Hom.hom zero
  rwa [Bimod.id_hom',bimod_zero_hom] at e

end CatLib.FusionGrading
