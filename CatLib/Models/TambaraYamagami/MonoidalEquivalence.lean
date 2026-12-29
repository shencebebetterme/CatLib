/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:22:50 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Equivalence
public import CatLib.Models.TambaraYamagami.Recoupling
public import CatLib.FusionCategory.FusionMultiplicity.Relabel

/-! # Tensor equivalences of the standard Tambara–Yamagami models

An isometry of bicharacters preserving `τ` induces a linear strong monoidal
equivalence. On a homogeneous line, it sends `a` to `e(a)` and fixes `m`.
-/

@[expose] public section

universe z
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory FusionMultiplicity

variable {A B k : Type z} [AddCommGroup A] [AddCommGroup B] [DecidableEq A] [DecidableEq B]
    [Field k] {χ : A → A → kˣ} {ψ : B → B → kˣ} {τ σ : k}

/-- The relabeling of the single-slot fusion rules induced by `f : A ≃+ B`. -/
def relabel (f : A ≃+ B) : (rules A).Relabel (rules B) where
  equiv := labelEquiv f
  unit := by simp [rules]
  slots _ _ _ := Equiv.refl _
  allows a b c i := by simp [rules]

namespace ParameterIso
variable [Fintype A] [Fintype B] [IsParameterPair χ τ] [IsParameterPair ψ σ]
    (e : ParameterIso χ τ ψ σ)

/-- Each forward recoupling matrix is transported by the parameter isometry. -/
theorem preserves : (relabel e.equiv).Preserves (recoupling χ τ) (recoupling ψ σ) :=
  fun a b c d p q => e.map_fSymbol a b c d p.1 q.1

/-- The equivalence `TY(A,χ,τ) ≌ TY(B,ψ,σ)` pulls graded spaces back
along the inverse label bijection. Its tensorator matches each summand. -/
def equivalence : (recoupling χ τ).Space ≌ (recoupling ψ σ).Space :=
  (relabel e.symm.equiv).equivalence e.symm.preserves

instance equivalence_linear : e.equivalence.functor.Linear k :=
  inferInstanceAs (((relabel e.symm.equiv).equivalence e.symm.preserves).functor.Linear k)

instance equivalence_monoidal : e.equivalence.functor.Monoidal :=
  inferInstanceAs (((relabel e.symm.equiv).equivalence e.symm.preserves).functor.Monoidal)

/-- On simple lines the functor realizes the original label map
`a ↦ e(a)`, `m ↦ m`. -/
def equivalenceLine (x : Label A) :
    e.equivalence.functor.obj (GradedVec.line k x) ≅
      (GradedVec.line k (labelEquiv e.equiv x) : (recoupling ψ σ).Space) :=
  ((relabel e.symm.equiv).lineIso (k := k) (labelEquiv e.equiv x) x (by
    cases x <;> simp [relabel, symm])).symm

end ParameterIso

/-- Parameter isomorphism gives an actual linear monoidal equivalence of
the standard recoupling categories, over any common coefficient field. -/
theorem equivalent_of_parameterIso [Fintype A] [Fintype B]
    [IsParameterPair χ τ] [IsParameterPair ψ σ] (e : ParameterIso χ τ ψ σ) :
    ∃ F : (recoupling χ τ).Space ≌ (recoupling ψ σ).Space,
      Nonempty F.functor.Monoidal ∧ F.functor.Linear k :=
  ⟨e.equivalence, ⟨e.equivalence_monoidal⟩, e.equivalence_linear⟩

end CatLib.TambaraYamagami
