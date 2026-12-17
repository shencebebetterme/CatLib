/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:06:38 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Symbol
public import CatLib.TwoCategory.Gray.Algebra.Basic

/-! # 10j symbols of algebra and module associators

Label the six edges away from vertex 4 by the algebra and the four
edges reaching it by a left module. The equality of the two pastings
is then the actual Gray module pentagon. Either orientation of the
10j symbol evaluates to the trace of the identity. The regular module
gives the corresponding algebra case.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray Gray.Pasting
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}
    {A X : B} {S : Gray.Algebra G A} (N : S.LeftModule X)

/-- The last vertex is distinguished. A triangle reaching it is
labelled by the action, every other triangle by multiplication. -/
def moduleSimplex : Simplex G :=
  ⟨A,A,A,X,A,A,X,A,X,X,S.mul,S.mul,N.act,S.mul,N.act,N.act,S.mul,N.act,N.act,N.act⟩

/-- The three successive 2-cells are precisely the long module pasting. -/
theorem module_long :
    (moduleSimplex N).long S.assoc N.assoc N.assoc = pentagonLong G S.mul N.act S.assoc N.assoc := by
  apply Iso.ext
  simp [Simplex.long, Arc.mapIso, Arc.map, Simplex.a0123, Simplex.a0134, Simplex.a1234,
    pentagonLong, post, pre, outer, Pasting.inner, comp_whiskerRight, precomp, postcomp]
  rfl

/-- The two 2-cells on the short side retain the disjoint Gray exchange. -/
theorem module_short :
    (moduleSimplex N).short N.assoc N.assoc = pentagonShort G S.mul N.act N.assoc := by
  apply Iso.ext
  simp [Simplex.short, Arc.mapIso, Arc.map, Simplex.a0234, Simplex.a0124, pentagonShort, precomp]
  rfl

/-- The closed 2-cell on this boundary is the identity for both orientations. -/
theorem module_circuit :
    (moduleSimplex N).circuit S.assoc N.assoc N.assoc N.assoc N.assoc = Iso.refl _ := by
  rw [Simplex.circuit_eq_refl_iff, module_long, module_short, N.pentagon]

variable {k : Type t} [Field k] [∀ Y Z : B, Abelian (Y ⟶ Z)]
    [∀ Y Z : B, Linear k (Y ⟶ Z)] [LocallyLinear k B] (h : TensorLinear k G)
    (T : CyclicTrace k ((moduleSimplex N).input ⟶ X) k)

theorem module_zPos :
    (moduleSimplex N).zPos h T (S.assoc.hom ⊗ₜ[k] (N.assoc.hom ⊗ₜ[k] (N.assoc.hom ⊗ₜ[k]
      (N.assoc.inv ⊗ₜ[k] N.assoc.inv)))) = T.tr (moduleSimplex N).start (𝟙 _) :=
  congrArg (T.tr (moduleSimplex N).start) (congrArg Iso.hom (module_circuit N))

theorem module_zNeg :
    (moduleSimplex N).zNeg h T (N.assoc.hom ⊗ₜ[k] (N.assoc.hom ⊗ₜ[k] (N.assoc.inv ⊗ₜ[k]
      (N.assoc.inv ⊗ₜ[k] S.assoc.inv)))) = T.tr (moduleSimplex N).start (𝟙 _) :=
  congrArg (T.tr (moduleSimplex N).start) (congrArg Iso.inv (module_circuit N))

end CatLib.TwoCategory.StateSum.TenJ
