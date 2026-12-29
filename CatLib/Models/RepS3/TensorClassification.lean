/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:02:09 +08:00
-/
module

public import CatLib.Models.RepS3.Numbering
public import CatLib.TensorCategory.Functor.Equivalence.Properties

/-! # Tensor categorifications of the representation ring of S₃

The phase of the three-plane associator in the vacuum channel classifies
the tensor category. Gauge invariance proves necessity without assuming
that an equivalence respects any chosen bases or marking.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepS3
open CategoryTheory MonoidalCategory TensorCategory FSymbol Symbols
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000

variable {C D : Type*} [Category* C] [FusionCategory ℂ C] [Category* D] [FusionCategory ℂ D]

/-- Equality of phases is necessary and sufficient, for any normal bases. -/
theorem Presentation.tensor_iff (P : Presentation C) (Q : Presentation D) :
    IsTensorEquivalent ℂ C D ↔ P.parameter = Q.parameter := by
  rw [isTensorEquivalent_iff]
  constructor
  · rintro ⟨E,m,ad,lin⟩
    obtain ⟨g,h⟩ := P.basis.exists_gauge Q.basis E.functor (fun i => (P.map Q E i).some)
    rw [P.assoc,Q.assoc] at h
    exact Subtype.ext (gauge_iff.mp ⟨g,h.symm⟩).symm
  · intro e
    have hf : P.basis.fSymbol = Q.basis.fSymbol := by rw [P.assoc,Q.assoc,e]
    obtain ⟨E,l,⟨m⟩,_⟩ := P.basis.tensor_equivalence Q.basis hf P.unital Q.unital
      P.generates Q.generates
    exact ⟨E,m,Functor.additive_of_preserves_binary_products E.functor,l⟩

def tensorMarking (z : Phase) : Marking (TensorModel z) :=
  (TensorModel.presentation z).marking

/-- All three matrix models are pairwise distinguished by tensor equivalence. -/
theorem tensor_iff (z w : Phase) :
    IsTensorEquivalent ℂ (TensorModel z) (TensorModel w) ↔ z = w :=
  (TensorModel.presentation z).tensor_iff (TensorModel.presentation w)

/-- The cubic phase extracted from any prescribed copy of the based ring. -/
def Marking.parameter (Q : Marking C) : Phase := Q.presentation.parameter

theorem Marking.tensor_iff_parameter (Q : Marking C) (R : Marking D) :
    IsTensorEquivalent ℂ C D ↔ Q.parameter = R.parameter :=
  Q.presentation.tensor_iff R.presentation

theorem Marking.based_iff_parameter (Q : Marking C) (R : Marking D) :
    Q.BasedEquivalent R ↔ Q.parameter = R.parameter :=
  (Q.based_iff R).trans (Q.tensor_iff_parameter R)

theorem Marking.tensor_iff (Q : Marking C) (z : Phase) :
    IsTensorEquivalent ℂ C (TensorModel z) ↔ Q.parameter = z :=
  Q.presentation.tensor_iff (TensorModel.presentation z)

theorem Marking.tensor (Q : Marking C) :
    IsTensorEquivalent ℂ C (TensorModel Q.parameter) :=
  (Q.tensor_iff _).mpr rfl

@[simp] theorem parameter_tensorMarking (z : Phase) : (tensorMarking z).parameter = z :=
  ((tensorMarking z).tensor_iff _).mp ((tensor_iff z z).mpr rfl)

/-- Uniqueness among the models even after forgetting the labels. -/
theorem Marking.existsUnique_tensor (Q : Marking C) :
    ∃! z : Phase, IsTensorEquivalent ℂ C (TensorModel z) :=
  ⟨Q.parameter,Q.tensor,fun z h => ((Q.tensor_iff z).mp h).symm⟩

/-- The equivalences may also be required to preserve all three labels. -/
theorem Marking.existsUnique_based (Q : Marking C) :
    ∃! z : Phase, Q.BasedEquivalent (tensorMarking z) := by
  simpa only [Q.based_iff] using Q.existsUnique_tensor

theorem Marking.parameter_eq (Q : Marking C) (P : Presentation C) :
    Q.parameter = P.parameter :=
  (Q.presentation.tensor_iff P).mp (Q.tensor.trans Q.tensor.symm)

/-- Read the complete invariant directly from any unital trivalent basis. -/
theorem Marking.parameter_of_basis (Q : Marking C) (P : Realization ℂ C N)
    (ε : 𝟙_ C ≅ P.X 0) (u : P.IsUnital 0 ε) (p : P.Generates) :
    (Q.parameter : ℂ) = phase P.fSymbol := by
  obtain ⟨R,_,e⟩ := Presentation.of_basis P ε u p
  rw [Q.parameter_eq R,e]

end CatLib.RepS3
