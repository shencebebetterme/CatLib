/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:17:25 +08:00
-/
module

public import CatLib.FusionCategory.BimoduleLinear
public import CatLib.FusionCategory.Grading.Bimodule
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.TensorCategory.Module.BimoduleSubcategory

/-! # The neutral component of the graded Morita dual

The algebra presentation in EGNO Lemma 9.8.3 starts with an algebra in
the neutral component. Its bimodules there give precisely the neutral
component of the induced grading, with the same relative tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
attribute [local instance] neutralFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [Group G] (γ : FusionGrading k C G)
    (A : Mon (γ.Component 1))

local notation "B" => Functor.obj (Functor.mapMon (ObjectProperty.ι (γ.component k C 1))) A
local notation "D" => Bimod (B) (B)

/-- The algebra construction of EGNO Lemma 9.8.3. Assuming the induced
algebra in the graded category has nonzero indecomposable semisimple
modules and is separable, its Morita dual is faithfully graded and its
neutral category is tensor equivalent to the original bimodule category. -/
theorem exists_bimodule_extension [Nonempty (SimpleClass (RightModules (B).X))]
    (sep : IsSeparableAlgebraObject (B).X)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := RightModules (B).X))
    (faithful : γ.IsFaithful) :
    letI := bimoduleFusion k (B) sep irr
    letI := (bimoduleFusion k (B) sep irr).rigid
    letI := (bimoduleFusion k (B) sep irr).monoidalPreadditive
    letI := SimpleClass.fintype k D
    ∃ δ : FusionGrading k D G, δ.IsFaithful ∧
      (∀ g M, δ.component k D g M ↔ γ.component k C g M.X) ∧
      ∃ e : Bimod A A ≌ δ.Component 1, Nonempty e.functor.Monoidal := by
  let := bimoduleFusion k (B) sep irr
  let := (bimoduleFusion k (B) sep irr).rigid
  let := (bimoduleFusion k (B) sep irr).monoidalPreadditive
  let := SimpleClass.fintype k D
  obtain ⟨δ, surj, comp⟩ := γ.exists_faithful_bimodule_grading sep irr A.X.property faithful
  let := (γ.componentExact 1).2
  exact ⟨δ, surj, comp,
    Bimodule.subcategoryEquivalence (γ.component k C 1) A A (δ.component k D 1) (comp 1),
    ⟨Bimodule.subcategoryEquivalenceMonoidal (γ.component k C 1) A (δ.component k D 1) (comp 1)⟩⟩

/-- For a connected separable algebra of the neutral component, both
module categories are automatically nonzero and indecomposable. The
Morita equivalences and the linear tensor identification of the new
neutral component can therefore be obtained from this algebra alone. -/
theorem exists_connected_bimodule_extension
    (sep : IsSeparableAlgebraObject A.X)
    (connected : Module.finrank k (𝟙_ (γ.Component 1) ⟶ A.X) = 1)
    (faithful : γ.IsFaithful) :
    let sepB : IsSeparableAlgebraObject (B).X := sep.map (γ.component k C 1).ι A.X
    let dim : Module.finrank k (𝟙_ C ⟶ (B).X) = 1 :=
      (tensorUnitHomEquiv (k := k) (γ.component k C 1).ι
        (γ.component k C 1).fullyFaithfulι A.X).finrank_eq.symm.trans connected
    letI := connectedBimoduleFusion k A sep connected
    letI := connectedBimoduleFusion k (B) sepB dim
    letI := (connectedBimoduleFusion k (B) sepB dim).rigid
    letI := (connectedBimoduleFusion k (B) sepB dim).monoidalPreadditive
    letI := SimpleClass.fintype k D
    Nonempty (MoritaDualEquivalence (C := γ.Component 1) («D» := Bimod A A)
      k (RightModules A.X)) ∧
    Nonempty (MoritaDualEquivalence (C := C) («D» := D) k (RightModules (B).X)) ∧
    ∃ δ : FusionGrading k D G, δ.IsFaithful ∧
      (∀ g M, δ.component k D g M ↔ γ.component k C g M.X) ∧
      ∃ e : Bimod A A ≌ δ.Component 1, Nonempty e.functor.Monoidal ∧ e.functor.Linear k := by
  let P := γ.component k C 1
  have sepB : IsSeparableAlgebraObject (B).X := sep.map P.ι A.X
  have dim : Module.finrank k (𝟙_ C ⟶ (B).X) = 1 :=
    (tensorUnitHomEquiv (k := k) P.ι P.fullyFaithfulι A.X).finrank_eq.symm.trans connected
  have := RightModules.simple_regular_of_finrank_one k A.X
    (RightModules.semisimple_of_fusion k sep _) connected
  have := RightModules.simple_regular_of_finrank_one k (B).X
    (RightModules.semisimple_of_fusion k sepB _) dim
  have : Nonempty (SimpleClass (RightModules A.X)) := ⟨SimpleClass.of (RightModules.regular A.X)⟩
  have : Nonempty (SimpleClass (RightModules (B).X)) := ⟨SimpleClass.of (RightModules.regular (B).X)⟩
  have irr := RightModules.indecomposable_of_separable_of_finrank_one k A.X sep connected
  have irrB := RightModules.indecomposable_of_separable_of_finrank_one k (B).X sepB dim
  let := bimoduleFusion k A sep irr
  let := bimoduleFusion k (B) sepB irrB
  let := (bimoduleFusion k (B) sepB irrB).rigid
  let := (bimoduleFusion k (B) sepB irrB).monoidalPreadditive
  let := SimpleClass.fintype k D
  obtain ⟨δ, surj, comp⟩ := γ.exists_faithful_bimodule_grading sepB irrB A.X.property faithful
  let := (γ.componentExact 1).2
  let e := Bimodule.subcategoryEquivalence P A A (δ.component k D 1) (comp 1)
  refine ⟨⟨bimoduleMoritaDual k A sep irr⟩, ⟨bimoduleMoritaDual k (B) sepB irrB⟩, δ, surj, comp, e,
    ⟨Bimodule.subcategoryEquivalenceMonoidal P A (δ.component k D 1) (comp 1)⟩, ?_⟩
  have := bimoduleForgetLinear k A sep irr
  have := bimoduleForgetLinear k (B) sepB irrB
  constructor
  intro X Y f r
  apply ObjectProperty.hom_ext
  apply Bimod.hom_ext
  change P.ι.map ((Bimod.forget A («B» := A)).map (r • f)) =
    (Bimod.forget (B) («B» := B)).map (r • (Bimodule.map P.ι A A).map f)
  rw [Functor.map_smul, Functor.map_smul, Functor.map_smul]
  rfl

end CatLib.FusionGrading
