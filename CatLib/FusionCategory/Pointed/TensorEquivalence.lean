/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:00:55 +08:00
-/
module

public import CatLib.TensorCategory.PointedVecG.Labelled
public import CatLib.Models.GradedVec.Twist.Classification
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.TensorCategory.Functor.Equivalence.Properties
import CatLib.Models.GradedVec.Scalar.Reconstruction
import CatLib.TensorCategory.Braided.Fusion

/-! # Pointed tensor equivalences at a prescribed grading group

The skeletal matrix presentation and the graded presentation use the
same cocycle. Composing their equivalences gives reconstruction for
fusion categories whose hom universe can differ from that of the field.
-/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
universe u
variable {G H k : Type u} [Group G] [Group H] [Field k]

/-- The intrinsic tensor-equivalence predicate for two twisted graded models. -/
theorem TwistedGradedVec.isTensorEquivalent_iff {ω : G → G → G → kˣ}
    {η : H → H → H → kˣ} (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) :
    IsTensorEquivalent k (TwistedGradedVec ω hω) (TwistedGradedVec η hη) ↔
      ∃ e : G ≃* H, hω.cohomologyClass = (hη.comap e.toMonoidHom).cohomologyClass := by
  rw [TensorCategory.isTensorEquivalent_iff, ← equivalent_iff_groupIso_cohomologyClass hω hη]
  constructor
  · rintro ⟨E,m,_,l⟩
    exact ⟨E,l,⟨m⟩⟩
  · rintro ⟨E,l,⟨m⟩⟩
    exact ⟨E,m,Functor.additive_of_preserves_binary_products _,l⟩

/-- Keep the input simple objects and all their degrees when reconstructing
a split pointed fusion category over an algebraically closed field. -/
theorem TensorCategory.IsGroupOfSimples.gradedEquivalence (k : Type u) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] {x : G → C} (hx : IsGroupOfSimples x) :
    ∃ (ω : G → G → G → kˣ) (h : IsAssociatorCocycle ω) (F : TwistedGradedVec ω h ⥤ C)
      (_ : F.Monoidal), F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧
        ∀ g, Nonempty (F.obj (GradedVec.line k g) ≅ x g) := by
  let := AdmitsFusion.ofExisting k C
  obtain ⟨ω,F,m,a,l,e,h⟩ := hx.exists_vecG (k := k)
  obtain ⟨E,lin,⟨mon⟩,u⟩ := VecG.gradedEquivalence ω
  let add := Functor.additive_of_preserves_binary_products E.functor
  exact ⟨ω.val,mem_associatorCocycles.mp ω.property,E.functor ⋙ F,inferInstance,
    inferInstance,inferInstance,inferInstance,fun g => ⟨F.mapIso (u g).some ≪≫ (h g).some⟩⟩

end CatLib
