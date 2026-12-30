/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-27 11:54:41 +08:00
-/
module

public import CatLib.FusionCategory.Grading.FaithfulSimple
public import CatLib.FusionCategory.Grading.UniversalIndex
public import CatLib.FusionCategory.Grading.LiftKernel
public import CatLib.TensorCategory.Semisimple.GradingCharacter

/-! # Universal fusion gradings and their characters

The universal property can be tested on faithful gradings in the universe of simple
classes. The resulting comparison maps work in any universe. They also transport the
action of a tensor automorphism from simple representatives to entire components.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type u) [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)]
local notation "U" => fusionUniversalGradingGroup k C
local notation "V" => semisimpleUniversalGradingGroup k C

/-- The two presentations of the universal group impose the same relations. -/
def fusionSemisimpleGradingEquiv : U ≃* V := by
  let d : SemisimpleGrading k C U := {
    degree := (fusionUniversalGrading k C).degree
    mul_degree i j l h := (fusionUniversalGrading k C).mul_degree i j l
      ((fusion_coeff_ne_zero_iff k i j l).mpr
        ((GrothendieckRing.composition_coeff_ne_zero_iff k (IsMultifusionCategory.semisimple k)
          i j l).mp h)) }
  let f := compositionGrading k C
  refine { (f.lift _) with
    invFun := d.lift _
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C x
    exact (congrArg (d.lift _) (f.lift_degree _ i)).trans (d.lift_degree _ i)
  · intro x
    obtain ⟨i,rfl⟩ := semisimpleUniversalGrading_faithful k (IsMultifusionCategory.semisimple k) x
    exact (congrArg (f.lift _) (d.lift_degree _ i)).trans (f.lift_degree _ i)

variable {k C} {G H : Type*} [Group G] [Group H]

/-- Every faithful grading factors uniquely through a universal one. -/
def FusionGrading.IsUniversal (γ : FusionGrading k C G) : Prop :=
  γ.IsFaithful _ ∧ ∀ {A : Type u} [Group A] (δ : FusionGrading k C A), δ.IsFaithful _ →
    ∃! f : G →* A, ∀ i, f (γ.degree i) = δ.degree i

/-- The presentation by simple classes and fusion relations is universal. -/
theorem fusionUniversalGrading_isUniversal (k : Type*) [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)] :
    (fusionUniversalGrading k C).IsUniversal :=
  ⟨fusionUniversalGrading_faithful k C, fun δ _ => fusionUniversalGrading_lift k C δ⟩

namespace FusionGrading

variable {γ : FusionGrading k C G} {δ : FusionGrading k C H}

/-- Testing simple representatives detects whether a map preserves homogeneous components. -/
theorem map_degree_iff (f : G → H) :
    (∀ i, f (γ.degree i) = δ.degree i) ↔
      ∀ g X, Simple X → γ.component k C g X → δ.component k C (f g) X := by
  constructor
  · intro h g X _ hx i hi
    rw [← h, hx i hi]
  · intro h i
    exact ((δ.component_simple_rep _ i).mp
      (h _ i.rep inferInstance ((γ.component_simple_rep _ i).mpr rfl))).symm

/-- Every degree-preserving map to a faithful grading is surjective. -/
theorem surjective_of_map_degree (hd : δ.IsFaithful _) {f : G → H}
    (hf : ∀ i, f (γ.degree i) = δ.degree i) : Function.Surjective f := by
  intro h
  obtain ⟨i,rfl⟩ := hd h
  exact ⟨_,hf i⟩

namespace IsUniversal

variable (h : γ.IsUniversal)

/-- Compare an arbitrary universal grading with the presentation by simple classes. -/
def equiv : U ≃* G := by
  refine MulEquiv.ofBijective (γ.lift _) ⟨?_, γ.lift_surjective _ h.1⟩
  obtain ⟨f,hf,_⟩ := h.2 (fusionUniversalGrading k C) (fusionUniversalGrading_faithful k C)
  apply Function.LeftInverse.injective (g := f)
  intro x
  obtain ⟨i,rfl⟩ := fusionUniversalGrading_faithful k C x
  exact (congrArg f (γ.lift_degree _ i)).trans (hf i)

theorem equiv_degree (i : SimpleClass C) :
    h.equiv ((fusionUniversalGrading k C).degree i) = γ.degree i := γ.lift_degree _ i

theorem equiv_symm_degree (i : SimpleClass C) :
    h.equiv.symm (γ.degree i) = (fusionUniversalGrading k C).degree i :=
  h.equiv.symm_apply_eq.mpr (h.equiv_degree i).symm

include h in
/-- The target may have any universe, and need not be faithful. -/
theorem lift (δ : FusionGrading k C H) : ∃! f : G →* H, ∀ i, f (γ.degree i) = δ.degree i := by
  apply (γ.factor_iff_neutral_le δ h.1).mpr
  rw [γ.lift_injective_iff.mp h.equiv.injective]
  exact δ.adjoint_le_neutral k C

include h in
/-- Universal gradings differ by a unique change of group preserving every component. -/
theorem unique_equiv (hd : δ.IsUniversal) :
    ∃! e : G ≃* H, ∀ g X, γ.component k C g X ↔ δ.component k C (e g) X := by
  let e := h.equiv.symm.trans hd.equiv
  have he (i : SimpleClass C) : e (γ.degree i) = δ.degree i :=
    (congrArg hd.equiv (h.equiv_symm_degree i)).trans (hd.equiv_degree i)
  refine ⟨e, fun g X => ?_, fun f hf => ?_⟩
  · exact ⟨fun hx i hi => (he i).symm.trans (congrArg e (hx i hi)),
      fun hx i hi => e.injective ((he i).trans (hx i hi))⟩
  · ext g
    obtain ⟨i,rfl⟩ := h.1 g
    have hdeg := (map_degree_iff (γ := γ) (δ := δ) f).mpr (fun g X _ => (hf g X).mp)
    exact (hdeg i).trans (he i).symm

include h in
/-- The neutral component is independent of the chosen universal grading. -/
theorem neutral : γ.component k C 1 = adjointSubcategory ⊤ := by
  exact γ.lift_injective_iff.mp h.equiv.injective

/-- Among faithful gradings, the neutral subcategory detects universality. -/
theorem iff_neutral : γ.IsUniversal ↔
    γ.IsFaithful _ ∧ γ.component k C 1 = adjointSubcategory ⊤ := by
  refine ⟨fun h => ⟨h.1,h.neutral⟩,fun ⟨hf,hn⟩ => ⟨hf,fun δ _ => ?_⟩⟩
  apply (γ.factor_iff_neutral_le δ hf).mpr
  rw [hn]
  exact δ.adjoint_le_neutral k C

/-- Tensor automorphisms of the identity as characters of any universal grading. -/
def characterEquiv : TensorIdentityAut C ≃* (G →* kˣ) :=
  (TensorIdentityAut.characterEquiv k (IsMultifusionCategory.semisimple k)).trans
    ((fusionSemisimpleGradingEquiv k C).symm.trans h.equiv).monoidHomCongrLeft

/-- The character acts by a single scalar on the entire homogeneous object. -/
theorem characterEquiv_spec (s : TensorIdentityAut C) {g : G} {X : C}
    (hx : γ.component k C g X) : s.app X = (h.characterEquiv s g : k) • 𝟙 X := by
  apply Semisimple.map_ext_simple (𝟭 C) (IsMultifusionCategory.semisimple k X)
  intro i f
  change f ≫ s.app X = f ≫ _
  by_cases hf : f = 0
  · simp [hf]
  have deg : ((fusionSemisimpleGradingEquiv k C).symm.trans h.equiv).symm g =
      (semisimpleUniversalGrading k C).degree i := by
    rw [← hx i ⟨f,hf⟩]
    exact (congrArg (fusionSemisimpleGradingEquiv k C) (h.equiv_symm_degree i)).trans
      ((compositionGrading k C).lift_degree _ i)
  rw [TensorIdentityAut.naturality, TensorIdentityAut.characterEquiv_spec k
    (IsMultifusionCategory.semisimple k), ← deg, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]
  rfl

include h in
/-- In the braided case, faithful degrees commute by the fusion rules. -/
theorem isMulCommutative [BraidedCategory C] : IsMulCommutative G :=
  (fusionBasedRingData (C := C) k).faithfulGrading_isMulCommutative
    (fusionBasedRingData_isFusion k).2 γ h.1 (fusionClassBasis_comm k)

end IsUniversal
end FusionGrading
end CatLib
