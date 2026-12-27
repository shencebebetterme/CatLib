/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:47:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.InvertibleCharacters

/-! # Realizing grading characters by invertibles

For an arbitrary grading, pull back characters along the comparison with the
universal grading. The resulting invertibles act by monodromy on the entire
homogeneous component. Faithfulness of the grading ensures distinct characters
correspond to distinct invertibles.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C : Type*} [Category* C]
  [BraidedFusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
  (γ : FusionGrading k C G) (nd : IsMugerNondegenerate C)

local notation "hU" => fusionUniversalGrading_isUniversal k C
local notation "eU" => MulEquiv.trans (TensorIdentityAut.monodromyEquiv k nd) (IsUniversal.characterEquiv (hU))

/-- The action of the dual of the grading group on simple objects by tensor product. -/
def characterLift : (G →* kˣ) →* (Skeleton C)ˣ :=
  (eU).symm.toMonoidHom.comp (MonoidHom.compHom' (γ.lift _))

theorem characterLift_spec (χ : G →* kˣ) :
    (eU) (γ.characterLift nd χ) = χ.comp (γ.lift _) :=
  (eU).apply_symm_apply _

theorem characterLift_injective (hγ : γ.IsFaithful _) :
    Function.Injective (γ.characterLift nd) := by
  intro χ ψ he
  have heq := (γ.characterLift_spec nd χ).symm.trans
    ((congrArg (eU) he).trans (γ.characterLift_spec nd ψ))
  apply MonoidHom.ext
  intro g
  obtain ⟨u, rfl⟩ := γ.lift_surjective _ hγ g
  exact DFunLike.congr_fun heq u

/-- The monodromy automorphism acts by a single scalar even on nonsimple objects. -/
theorem characterLift_app (χ : G →* kˣ) {g : G} {X : C} (hx : γ.component k C g X) :
    (TensorIdentityAut.monodromyEquiv k nd (γ.characterLift nd χ)).app X =
      (χ g : k) • 𝟙 X := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple k X)
  intro i f
  change f ≫ _ = f ≫ _
  by_cases hf : f = 0
  · simp [hf]
  have hi := ((fusionUniversalGrading k C).component_simple_rep _ i).mpr rfl
  rw [TensorIdentityAut.naturality, (hU).characterEquiv_spec _ hi,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]
  have eq := DFunLike.congr_fun (γ.characterLift_spec nd χ) ((fusionUniversalGrading k C).degree i)
  have eq' := eq.trans (congrArg χ ((γ.lift_degree _ i).trans (hx i ⟨f, hf⟩)))
  exact congrArg (fun t : kˣ => (t : k) • f) eq'

/-- The grading character is realized by double braiding with its invertible lift. -/
theorem characterLift_braiding (χ : G →* kˣ) {g : G} {X : C} (hx : γ.component k C g X) :
    let J := (fromSkeleton C).obj (γ.characterLift nd χ).val
    (doubleBraiding J X).hom = (χ g : k) • 𝟙 (J ⊗ X) := by
  dsimp only
  rw [← TensorIdentityAut.ofInvertible_spec
    (TensorIdentityAut.invertibleRepresentative (γ.characterLift nd χ))]
  exact (congrArg (fun f : X ⟶ X => (fromSkeleton C).obj (γ.characterLift nd χ).val ◁ f)
    (γ.characterLift_app nd χ hx)).trans (by rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id])

/-- An invertible with the required monodromy on simple representatives
is isomorphic to the canonical lift. -/
theorem characterLift_unique (χ : G →* kˣ) {Y : C} (hy : IsTensorInvertible Y)
    (hβ : ∀ i : SimpleClass C, (doubleBraiding Y i.rep).hom =
      (χ (γ.degree i) : k) • 𝟙 (Y ⊗ i.rep)) :
    Nonempty ((fromSkeleton C).obj (γ.characterLift nd χ).val ≅ Y) := by
  let y := ((isTensorInvertible_iff_isUnit Y).mp hy).unit
  have eq : γ.characterLift nd χ = y := by
    apply (TensorIdentityAut.monodromyEquiv k nd).injective
    apply TensorIdentityAut.ext
    intro X
    apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple k X)
    intro i f
    change f ≫ _ = f ≫ _
    rw [TensorIdentityAut.naturality, TensorIdentityAut.naturality,
      γ.characterLift_app nd χ ((γ.component_simple_rep _ i).mpr rfl)]
    congr 1
    let := hy.isEquivalence_tensorLeft
    apply (tensorLeft Y).map_injective
    change Y ◁ _ = Y ◁ _
    rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, ← hβ]
    exact (TensorIdentityAut.monodromyEquiv_spec k nd hy i.rep).symm
  rw [eq]
  exact ⟨fromSkeletonToSkeletonIso Y⟩

end CatLib.FusionGrading
