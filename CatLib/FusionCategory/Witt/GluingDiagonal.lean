/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:16:40 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Gluing
public import CatLib.FusionCategory.Witt.Diagonal

/-! # The diagonal gluing theorem

A braid-reversing equivalence of the local module categories gives a
Lagrangian algebra in the ambient product. The simple labels of the
second local category index the summands, with duality on the first side.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Model k} {I : Type*} [Fintype I] (p : Product X Y Z)
    (A : X.C) [MonObj A] (hA : IsConnectedEtaleAlgebraObject k A)
    (R : Y.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject k R)
    (a : I ≃ SimpleClass (LocalModules R))

/-- The braid-reversing equivalence used in a gluing, oriented from
the right local category to the left one. -/
abbrev LocalDualEquivalence : Type (u+1) := by
  letI := LocalModules.braidedFusion k A hA
  letI := LocalModules.braidedFusion k R hR
  letI := reverseBraiding (LocalModules R)
  exact LinearBraidedEquivalence k (LocalModules R) (LocalModules A)

variable (e : LocalDualEquivalence A hA R hR)

/-- Dualize the simple of the right local category and transport it to the left. -/
abbrev dualPartner (i : I) : LocalModules A := by
  letI := LocalModules.braidedFusion k R hR
  letI := LocalModules.braidedFusion k A hA
  let V := (fusionDualClass k (a i)).rep
  letI := reverseBraiding (LocalModules R)
  exact e.equiv.functor.obj V

/-- The diagonal algebra lifted from a pair of local module categories.
No ribbon or positivity assumptions enter the construction. -/
theorem glue :
    ∃ L : Mon Z.C, IsLagrangianAlgebra k L.X ∧
      Nonempty (L.X ≅ ⨁ fun i : I =>
        p.F.obj (dualPartner A hA R hR a e i).obj.A ⊗ p.G.obj (a i).rep.obj.A) := by
  let := LocalModules.braidedFusion k R hR
  let := SimpleClass.fintype k (LocalModules R)
  apply p.lift_lagrangian A hA R hR (dualPartner A hA R hR a e) (fun i => (a i).rep)
  intro T q
  obtain ⟨L,lag,⟨d⟩⟩ := q.swap.diagonal e
  refine ⟨L,lag,⟨d ≪≫ ?_⟩⟩
  symm
  exact biproduct.whiskerEquiv a (fun i =>
    β_ (q.G.obj (a i).rep) (q.F.obj (dualPartner A hA R hR a e i)))

end CatLib.Witt.Product
