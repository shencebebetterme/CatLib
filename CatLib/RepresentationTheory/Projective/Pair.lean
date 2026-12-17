/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:45:30 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Conjugate
public import CatLib.RepresentationTheory.Projective.Nondegenerate

/-! # Nondegenerate subgroup pairs up to conjugacy (EGNO 7.12.24)

The quotient identifies both conjugate subgroups and cohomologous choices
of multiplier. Its representatives retain the subgroup and the cocycle,
so their projective representation categories can be formed directly.
-/

@[expose] public section
namespace CatLib.ProjectiveRep
universe u

/-- A subgroup equipped with a normalized nondegenerate multiplier. -/
structure Pair (k G : Type u) [Field k] [Group G] [Finite G] where
  /-- The subgroup of the ambient finite group. -/
  H : Subgroup G
  /-- The multiplier of the chosen projective lifts. -/
  ψ : H → H → kˣ
  /-- Associativity of twisted multiplication. -/
  cocycle : IsSubgroupAlgebraCochain (fun _ _ _ => 1) H ψ
  /-- Together with the cocycle identity this gives both unit laws. -/
  normalized : ψ 1 1 = 1
  /-- The twisted group algebra is simple. -/
  nondegenerate : Nondegenerate cocycle normalized

namespace Pair
variable (k G : Type u) [Field k] [Group G] [Finite G]

/-- The equivalence relation on the pairs of Corollary 7.12.24. -/
instance setoid : Setoid (Pair k G) where
  r P Q := Conjugate P.ψ Q.ψ
  iseqv := ⟨fun P => Conjugate.refl P.ψ, fun h => h.symm, fun h t => h.trans t⟩

/-- Conjugacy classes of subgroups with nondegenerate cocycle class. -/
abbrev Classes := Quotient (setoid k G)

variable {k G}

/-- Pass to the class of a representative. -/
def classOf (P : Pair k G) : Classes k G := Quotient.mk _ P

@[simp] theorem classOf_eq_iff (P Q : Pair k G) :
    P.classOf = Q.classOf ↔ Conjugate P.ψ Q.ψ :=
  Quotient.eq

theorem classOf_surjective : Function.Surjective (classOf (k := k) (G := G)) :=
  Quotient.mk_surjective

/-- Only subgroups of central type can occur in a pair. -/
theorem isCentralType (P : Pair k G) : IsCentralType k P.H :=
  P.nondegenerate.isCentralType

end Pair
end CatLib.ProjectiveRep
