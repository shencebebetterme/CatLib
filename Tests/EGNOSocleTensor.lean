/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:36:42 +08:00
-/
import CatLib.TensorCategory.SocleTensor

/-! EGNO 4.12.6 in a locally finite category with the Chevalley property. -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [LocallyFinite k C]
  (h : HasChevalleyProperty (C := C)) {X Y : C}
include h k

example {i j : ℕ} {S : Subobject X} {T : Subobject Y} {P : Subobject (X ⊗ Y)}
    (s : IsSocleLayer X (i + 1) S) (t : IsSocleLayer Y (j + 1) T)
    (p : IsSocleLayer (X ⊗ Y) (i + j + 1) P) :
    P.Factors (S.arrow ⊗ₘ T.arrow) :=
  IsSocleLayer.tensor_factors k h s t p (by omega)

example {i j : ℕ} (s : coradicalFiltration C i X) (t : coradicalFiltration C j Y) :
    coradicalFiltration C (i + j) (X ⊗ Y) :=
  h.tensor_mem_coradical k s t

example (X Y : C) :
    loewyLength k (X ⊗ Y) ≤ loewyLength k X + loewyLength k Y - 1 :=
  h.loewyLength_tensor_le k X Y

#print axioms CatLib.HasChevalleyProperty.tensor_step
#print axioms CatLib.IsSocleLayer.tensor_factors
#print axioms CatLib.IsSocleLayer.tensor_top
#print axioms CatLib.HasChevalleyProperty.tensor_mem_coradical
#print axioms CatLib.HasChevalleyProperty.loewyLength_tensor_le
