/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Lemmas on equivariantly homotopic maps.
-/
public import CatLib.HigherCategory.EquivariantHomotopy

@[expose] public section
/-! # Lemmas on equivariantly homotopic maps -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace HigherCat

section Maps

variable (P Y : SSet.{u})

/-- Precomposition with a map `f : P' ⟶ P`, as a map of internal homs. -/
def ihomPrecomp {P P' : SSet.{u}} (f : P' ⟶ P) (Y : SSet.{u}) :
    (ihom P).obj Y ⟶ (ihom P').obj Y where
  app n := ↾fun a => (Functor.HomObj.ofNatTrans f).comp a
  naturality n m θ := by
    ext a
    rfl

end Maps

section Equivariant

variable (G : SSet.{u}) [MonObj G] {P P' Y : SSet.{u}} [ModObj G P] [ModObj G P'] [ModObj G Y]

/-- The first projection of a product with the diagonal action is equivariant. -/
theorem isModHom_fst_tensorModObj (P Q : SSet.{u}) [ModObj G P] [ModObj G Q] :
    letI := tensorModObj G P Q
    IsModHom G (fst P Q) := by
  let _ := tensorModObj G P Q
  exact (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

/-- The second projection of a product with the diagonal action is equivariant. -/
theorem isModHom_snd_tensorModObj (P Q : SSet.{u}) [ModObj G P] [ModObj G Q] :
    letI := tensorModObj G P Q
    IsModHom G (snd P Q) := by
  let _ := tensorModObj G P Q
  exact (isModHom_iff_smulApp G _ _ _).2 fun _ _ _ => rfl

end Equivariant

end HigherCat
