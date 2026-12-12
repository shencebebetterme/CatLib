module

public import CatLib.Models.GradedVec.LineVectors

/-! # Dimensions of morphisms between homogeneous lines -/

@[expose] public section
open CategoryTheory
open scoped Classical
namespace CatLib.GradedVec
universe u

/-- Homogeneous lines have a single degree-preserving map up to scalar
when the degrees agree, and zero morphism space otherwise. -/
theorem lineHom_finrank (k : Type u) [Field k] {ι : Type u} (a b : ι) :
    Module.finrank k (GradedVec.line k a ⟶ GradedVec.line k b) =
      if b = a then 1 else 0 := by
  rw [(GradedVec.fromLineLinearEquiv (GradedVec.line k b) a).finrank_eq]
  by_cases hba : b = a
  · subst b
    rw [ite_eq_left rfl]
    exact (GradedVec.lineSelf k a).toLinearEquiv.finrank_eq.trans (Module.finrank_self k)
  · rw [ite_eq_right hba]
    have : Subsingleton ((line k b).obj.obj ⟨a⟩) := GradedVec.line_off k hba
    exact Module.finrank_zero_of_subsingleton

end CatLib.GradedVec
