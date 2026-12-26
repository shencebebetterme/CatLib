/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.TensorCategory.Condensation.SequentialTensor
public import CatLib.TensorCategory.LocalModule.MonoidalLinear

/-! # Sequential condensation is braided monoidal

The flattening functor is already an equivalence and lax braided. To invert its
tensor comparison, descend the ambient projection first along the action of
the base algebra and then along the relative action. This uses only the two
relative tensor products, without dimension or semisimplicity assumptions.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (A : C) [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  (B : CommMon (LocalModules A))
  [HasCoequalizers (LocalModules A)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : LocalModules A, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "G" => flattenLocal A B
local notation "V" => Functor.obj (ambientAlgebra A) B
local notation "U" => forget (CommMon.X (V))
local instance relativeComm : IsCommMonObj B.X := B.comm
local instance ambientComm : IsCommMonObj (V).X := (V).comm


/-- The composite of the two balanced projections, in the ambient category. -/
def sequentialQuotient (M N : LocalModules B.X) :
    M.obj.A.obj.A ⊗ N.obj.A.obj.A ⟶ (M ⊗ N).obj.A.obj.A :=
  tensorπ M.obj.A N.obj.A ≫ (tensorπ M N).hom.f

@[reassoc] theorem tensorπ_flattenTensorator (M N : LocalModules B.X) :
    tensorπ ((G).obj M) ((G).obj N) ≫ (flattenTensorator A B M N).hom.f =
      sequentialQuotient A B M N := by
  have h := quotient_flattenTensorator A B M N
  change μ (U) ((G).obj M) ((G).obj N) ≫ (U).map (flattenTensorator A B M N) =
    μ (forget A) M.obj.A N.obj.A ≫ (forget A).map (μ (forget B.X) M N) at h
  rw [forget_tensorator, forget_tensorator, forget_tensorator] at h
  exact h

/-- Maps of base modules out of a two-stage tensor product are determined by
their value on the ambient tensor product. -/
theorem sequentialQuotient_hom_ext {M N : LocalModules B.X} {Z : LocalModules A}
    {f g : (M ⊗ N).obj.A ⟶ Z}
    (h : sequentialQuotient A B M N ≫ f.hom.f = sequentialQuotient A B M N ≫ g.hom.f) : f = g := by
  rw [← cancel_epi (tensorπ M N)]
  apply hom_ext
  rw [← cancel_epi (tensorπ M.obj.A N.obj.A), comp_val, comp_val]
  simpa only [sequentialQuotient, Category.assoc] using h

/-- A balanced map for the ambient algebra which intertwines the base
actions descends to a morphism of base modules. -/
theorem sequentialQuotient_desc {M N : LocalModules B.X} {Z : LocalModules A}
    (q : M.obj.A.obj.A ⊗ N.obj.A.obj.A ⟶ Z.obj.A)
    (h : ((G).obj M).obj.a ▷ N.obj.A.obj.A ≫ q =
      (α_ M.obj.A.obj.A (V).X N.obj.A.obj.A).hom ≫
        M.obj.A.obj.A ◁ ((β_ (V).X N.obj.A.obj.A).hom ≫ ((G).obj N).obj.a) ≫ q)
    (hA : q ▷ A ≫ Z.obj.a = (α_ M.obj.A.obj.A N.obj.A.obj.A A).hom ≫
      M.obj.A.obj.A ◁ N.obj.A.obj.a ≫ q) :
    ∃ g : (M ⊗ N).obj.A ⟶ Z, sequentialQuotient A B M N ≫ g.hom.f = q := by
  have h1 : M.obj.A.obj.a ▷ N.obj.A.obj.A ≫ q =
      (α_ M.obj.A.obj.A A N.obj.A.obj.A).hom ≫
        M.obj.A.obj.A ◁ ((β_ A N.obj.A.obj.A).hom ≫ N.obj.A.obj.a) ≫ q := by
    rw [← flatten_restrict_action A B M.obj, ← flatten_restrict_action A B N.obj]
    erw [comp_whiskerRight, Category.assoc, h, associator_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_left_assoc]
    rfl
  let q₁ : M.obj.A ⊗ N.obj.A ⟶ Z := homMk (tensorDesc q h1) (by
    rw [← cancel_epi (tensorπ M.obj.A N.obj.A ▷ A), tensorπ_act_assoc, tensorπ_desc,
      ← comp_whiskerRight_assoc, tensorπ_desc, hA])
  have hq₁ : tensorπ M.obj.A N.obj.A ≫ q₁.hom.f = q := tensorπ_desc _ h1
  have h2 : M.obj.a ▷ N.obj.A ≫ q₁ =
      (α_ M.obj.A B.X N.obj.A).hom ≫ M.obj.A ◁ ((β_ B.X N.obj.A).hom ≫ N.obj.a) ≫ q₁ := by
    apply hom_ext
    rw [← cancel_epi (tensorπ (M.obj.A ⊗ B.X) N.obj.A),
      ← cancel_epi (tensorπ M.obj.A B.X ▷ N.obj.A.obj.A)]
    simp only [comp_val]
    change ((flatten A B).obj M.obj).a ▷ N.obj.A.obj.A ≫ q =
      _ ≫ M.obj.A.obj.A ◁ ((β_ (V).X N.obj.A.obj.A).hom ≫ ((flatten A B).obj N.obj).a) ≫ q at h
    rw [flatten_action, flatten_action] at h
    erw [tensorπ_whiskerRight_assoc, hq₁, ← comp_whiskerRight_assoc, h, tensorπ_associator_assoc,
      tensorπ_whiskerLeft_assoc, hq₁, comp_val, ← whiskerLeft_comp_assoc, tensorπ_braiding_assoc]
    rfl
  refine ⟨tensorDesc q₁ h2, ?_⟩
  have h3 : (tensorπ M N).hom.f ≫ (tensorDesc q₁ h2).hom.f = q₁.hom.f :=
    congrArg (fun f => f.hom.f) (tensorπ_desc q₁ h2)
  rw [sequentialQuotient, Category.assoc, h3, hq₁]

/-- Invert the comparison by factoring the one-stage quotient through
both successive projections. -/
theorem isIso_flattenTensorator (M N : LocalModules B.X) :
    IsIso (flattenTensorator A B M N) := by
  let T := (G).obj M ⊗ (G).obj N
  let q := tensorπ ((G).obj M) ((G).obj N)
  let R := restrictLocal A B T
  let f : T ⟶ (G).obj (M ⊗ N) := flattenTensorator A B M N
  have hfq : q ≫ f.hom.f = sequentialQuotient A B M N := tensorπ_flattenTensorator A B M N
  have hqA : q ▷ A ≫ R.obj.a = (α_ M.obj.A.obj.A N.obj.A.obj.A A).hom ≫
      M.obj.A.obj.A ◁ N.obj.A.obj.a ≫ q := by
    change q ▷ A ≫ T.obj.A ◁ (extensionMap A B).hom.hom ≫ T.obj.a = _
    have hT := tensorπ_act ((G).obj M) ((G).obj N)
    rw [← flatten_restrict_action A B N.obj]
    erw [← whisker_exchange_assoc, hT, associator_naturality_right_assoc,
      ← whiskerLeft_comp_assoc]
    rfl
  obtain ⟨g, hg⟩ := sequentialQuotient_desc A B (M := M) (N := N) (Z := R) q
    (tensorπ_condition ((G).obj M) ((G).obj N)) hqA
  let f' : R ⟶ (M ⊗ N).obj.A := homMk f.hom.f (by
    change (T.obj.A ◁ (extensionMap A B).hom.hom ≫ T.obj.a) ≫ f.hom.f = _
    rw [← flatten_restrict_action A B (M ⊗ N).obj]
    erw [Category.assoc, hom_comm f, whisker_exchange_assoc]
    rfl)
  have hi : IsIso ((forget (V).X).map f) := by
    change IsIso f.hom.f
    refine ⟨⟨g.hom.f, ?_, ?_⟩⟩
    · rw [← cancel_epi q, reassoc_of% hfq, hg, Category.comp_id]
    · have h : g ≫ f' = 𝟙 (M ⊗ N).obj.A := sequentialQuotient_hom_ext A B (M := M) (N := N) (by
        rw [comp_val, reassoc_of% hg, id_val, Category.comp_id]
        exact hfq)
      exact congrArg (fun i => i.hom.f) h
  exact isIso_of_reflects_iso f (forget (V).X)

/-- The canonical lax braided structure on flattening is strong. -/
instance flattenBraided : (G).Braided := by
  letI : IsIso (ε (G)) := (flattenUnitIso A B).isIso_hom
  letI (M N : LocalModules B.X) : IsIso (μ (G) M N) := isIso_flattenTensorator A B M N
  letI := Functor.Monoidal.ofLaxMonoidal (G)
  exact { (inferInstance : (G).LaxBraided), (inferInstance : (G).Monoidal) with }

/-- The equivalence given by restricting and flattening modules is braided
under the same coequalizer hypotheses as the two tensor products. -/
instance sequentialEquivalenceBraided : (sequentialEquivalence A B).functor.Braided :=
  flattenBraided A B

instance flattenLocal_isEquivalence : (G).IsEquivalence :=
  inferInstanceAs (sequentialEquivalence A B).functor.IsEquivalence

/-- The two ways of forgetting both actions have identical structure maps. -/
def forgetFlatten : forget B.X ⋙ forget A ⟶ (G) ⋙ (U) :=
  𝟙 (forget B.X ⋙ forget A)

instance forgetFlatten_monoidal : NatTrans.IsMonoidal (forgetFlatten A B) where
  unit := by
    change ε (forget B.X ⋙ forget A) ≫ 𝟙 _ = ε (U) ≫ 𝟙 _
    rw [unit_flattenLocal A B]
    rfl
  tensor M N := by
    change μ (forget B.X ⋙ forget A) M N ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (U) ((G).obj M) ((G).obj N) ≫ (U).map (flattenTensorator A B M N)
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, quotient_flattenTensorator]

section Linear
variable [Preadditive C] [MonoidalPreadditive C]

instance flattenLocal_additive : (G).Additive where
  map_add := by intros; apply hom_ext; rfl

instance flattenLocal_linear (k : Type*) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    (G).Linear k where
  map_smul _ _ := by apply hom_ext; rfl

/-- Successive condensation as a linear braided equivalence, without
a field, dimension formulas, or a choice of fusion structure. -/
def sequentialLinearEquivalence (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C] :
    LinearBraidedEquivalence k (LocalModules B.X) (LocalModules (V).X) where
  equiv := sequentialEquivalence A B
  additive := flattenLocal_additive A B
  linear := flattenLocal_linear A B k

end Linear
end CatLib.LocalModules
