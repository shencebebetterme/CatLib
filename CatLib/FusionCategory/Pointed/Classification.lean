/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:02:58 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GradedPresentation
public import CatLib.Models.GradedVec.Twist.Reconstruction

/-! # Reconstruction from group-labelled simple objects

The associator on homogeneous lines determines the twist on graded spaces.
For a split semisimple category with the multiplication rules of a group, the
resulting equivalence preserves the prescribed labels even for an infinite group.
Pointed fusion categories over an algebraically closed field are a special case.
See Etingof–Gelaki–Nikshych–Ostrik, *Tensor Categories*, §4.10.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedFusionCategory
open CategoryTheory CategoryTheory.MonoidalCategory
universe u v
variable (k : Type u) [Field k] {C : Type v} [Category.{u} C]

section
variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Comparing associators on triples of homogeneous lines produces a twist
for which the given inverse functor is strong monoidal. Its action on objects
and morphisms remains unchanged. -/
theorem reconstructOnInverse
    {G : Type u} [Group G] (e : C ≌ GradedVec k G) [e.functor.Linear k]
    (u₀ : 𝟙_ (GradedVec k G) ≅ e.functor.obj (𝟙_ C))
    (v₂ : curriedTensorPre e.functor ≅ curriedTensorPost e.functor) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω),
      let E : TwistedGradedVec ω hω ≌ C := e.symm
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let F := e.inverse
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  let split : IsSplit k (GradedVec k G) := by
    intro X _
    obtain ⟨a, ⟨q⟩⟩ := GradedVec.line_iso_simple k X
    exact bijective_algebraMap_end_of_iso q (GradedVec.line_scalars k a)
  let ε := e.unitIso.app (𝟙_ C) ≪≫ F.mapIso u₀.symm
  let pair (X Y : GradedVec k G) : F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y) :=
    e.functor.preimageIso (((v₂.app (F.obj X)).app (F.obj Y)).symm ≪≫
      (e.counitIso.app X ⊗ᵢ e.counitIso.app Y) ≪≫ (e.counitIso.app (X ⊗ Y)).symm)
  let μ := Semisimple.tensorComparison k F split (GradedVec.semisimple k) (fun i j => pair i.rep j.rep)
  let ω := GradedVec.associatorScalar F μ
  let hω := GradedVec.associatorScalar_isCocycle F ε μ
  exact ⟨ω, hω, inferInstanceAs (F.Linear k), ⟨(GradedVec.reconstructedCoreMonoidal F ε μ).toMonoidal⟩⟩

/-- A graded multiplicity presentation promotes to a tensor equivalence Vec_G^ω ≌ C. -/
theorem reconstructOn
    {G : Type u} [Group G] (e : C ≌ GradedVec k G) [e.functor.Linear k]
    (u₀ : 𝟙_ (GradedVec k G) ≅ e.functor.obj (𝟙_ C))
    (v₂ : curriedTensorPre e.functor ≅ curriedTensorPost e.functor) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨ω, hω, h⟩ := reconstructOnInverse k e u₀ v₂
  exact ⟨ω, hω, e.symm, h⟩

/-- EGNO 4.10.3, reconstruction with the basis of the group ring fixed.
The equivalence carries each homogeneous line to its prescribed representative.
No finiteness of the group or algebraic closure of the field is required. -/
theorem reconstructWithLabels {G : Type u} [Group G]
    (split : IsSplit k C) (ss : ∀ X : C, IsFiniteSemisimple X) (label : G ≃ SimpleClass C)
    (unit : Nonempty ((label 1).rep ≅ 𝟙_ C))
    (pair : ∀ g h : G, Nonempty ((label (g * h)).rep ≅ (label g).rep ⊗ (label h).rep)) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal ∧
      ∀ g : G, Nonempty (E.functor.obj (GradedVec.line k g) ≅ (label g).rep) := by
  obtain ⟨e, lin, ⟨u₀⟩, ⟨v₂⟩, lines⟩ := gradedPresentationWithLabels k split ss label unit pair
  obtain ⟨ω, hω, hlin, mon⟩ := reconstructOnInverse k e u₀ v₂
  exact ⟨ω, hω, e.symm, hlin, mon, fun g =>
    ⟨e.inverse.mapIso (lines g).some.symm ≪≫ (e.unitIso.app _).symm⟩⟩

end

/-- Every pointed fusion category over an algebraically closed field admits a
k-linear tensor equivalence Vec_G^ω ≌ C for a finite group G and a 3-cocycle ω. -/
theorem exists_twistedGradedEquivalence [PointedFusionCategory k C] [IsAlgClosed k] :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : G → G → G → kˣ)
      (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨G, inst, fin, e, lin, ⟨u₀⟩, ⟨v₂⟩⟩ := exists_gradedPresentation (C := C) k
  exact ⟨G, inst, fin, reconstructOn k e u₀ v₂⟩

end CatLib.PointedFusionCategory
