module

public import CatLib.FusionCategory.Pointed.GradedPresentation
public import CatLib.Models.GradedVec.Twist.Reconstruction

/-! # Reconstruction of pointed fusion categories

Every pointed fusion category over an algebraically closed field is linearly
tensor equivalent to Vec_G^ω. The group consists of the invertible classes and
the associator on homogeneous lines determines ω. See Etingof–Gelaki–Nikshych–
Ostrik, *Tensor Categories*, §4.10.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedFusionCategory
open CategoryTheory CategoryTheory.MonoidalCategory
universe u v
variable (k : Type u) [Field k] {C : Type v} [Category.{u} C]

/-- A graded multiplicity presentation promotes to a tensor equivalence Vec_G^ω ≌ C,
with ω obtained by comparing associators on triples of homogeneous lines. -/
theorem reconstructOn [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    {G : Type u} [Group G] (e : C ≌ GradedVec k G) [e.functor.Linear k]
    (u₀ : 𝟙_ (GradedVec k G) ≅ e.functor.obj (𝟙_ C))
    (v₂ : curriedTensorPre e.functor ≅ curriedTensorPost e.functor) :
    ∃ (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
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
  let E : TwistedGradedVec ω hω ≌ C := e.symm
  exact ⟨ω, hω, E, inferInstanceAs (F.Linear k), ⟨(GradedVec.reconstructedCoreMonoidal F ε μ).toMonoidal⟩⟩

/-- Every pointed fusion category over an algebraically closed field admits a
k-linear tensor equivalence Vec_G^ω ≌ C for a finite group G and a 3-cocycle ω. -/
theorem exists_twistedGradedEquivalence [PointedFusionCategory k C] [IsAlgClosed k] :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (ω : G → G → G → kˣ)
      (hω : IsAssociatorCocycle ω) (E : TwistedGradedVec ω hω ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨G, inst, fin, e, lin, ⟨u₀⟩, ⟨v₂⟩⟩ := exists_gradedPresentation (C := C) k
  exact ⟨G, inst, fin, reconstructOn k e u₀ v₂⟩

end CatLib.PointedFusionCategory
