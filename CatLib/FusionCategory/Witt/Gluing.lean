/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:13:35 +08:00
-/
module

public import CatLib.FusionCategory.Witt.GluingFactor
public import CatLib.FusionCategory.Witt.LagrangianExtension

/-! # Lifting decomposed Lagrangian algebras from two local factors

A decomposition of a Lagrangian algebra into pure tensors in a product
of local module categories lifts to a Lagrangian algebra in the original
product. On each summand the lift forgets the two module actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits LocalModules Preadditive
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y Z : Model k} {I : Type*} [Fintype I]

/-- A Lagrangian algebra with prescribed decomposition lifts through a
connected étale condensation. Each summand lifts to its carrier. -/
theorem Model.lift_lagrangian_blocks (Z : Model k) (A : Z.C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A)
    (B : I → LocalModules A) (P : I → Z.C)
    (e : ∀ i, (LocalModules.forget A).obj (B i) ≅ P i) :
    letI := LocalModules.braidedFusion k A h
    ∀ L : Mon (LocalModules A), IsLagrangianAlgebra k L.X → (L.X ≅ ⨁ B) →
    ∃ M : Mon Z.C, IsLagrangianAlgebra k M.X ∧ Nonempty (M.X ≅ ⨁ P) := by
  let := h.1.1
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  intro L lag blocks
  let : IsCommMonObj L.X := lag.1.1.1
  let D : CommMon (LocalModules A) := CommMon.mk L.X
  let F := LocalModules.forget A
  have : PreservesBiproduct B F := by
    refine ⟨fun hb => ⟨isBilimitOfTotal _ ?_⟩⟩
    simp_rw [F.mapBicone_π, F.mapBicone_ι, ← F.map_comp]
    erw [← F.map_sum, ← F.map_id, IsBilimit.total hb]
  exact ⟨((ambientAlgebra A).obj D).toMon,
    (ambientAlgebra_lagrangian_iff k A h Z.nd D).mpr lag,
    ⟨F.mapIso blocks ≪≫ F.mapBiproduct B ≪≫ biproduct.mapIso e⟩⟩

namespace Product
variable (p : Product X Y Z)

/-- Condensing the second factor lifts every decomposed Lagrangian with
the carrier of each second-factor local module in its original position. -/
theorem lift_lagrangian_right (R : Y.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject k R)
    (H : I → X.C) (P : I → LocalModules R)
    (lift : ∀ {T : Model k} (q : Product X (Y.condense R hR) T),
      ∃ L : Mon T.C, IsLagrangianAlgebra k L.X ∧
        Nonempty (L.X ≅ ⨁ fun i => q.F.obj (H i) ⊗ q.G.obj (P i))) :
    ∃ L : Mon Z.C, IsLagrangianAlgebra k L.X ∧
      Nonempty (L.X ≅ ⨁ fun i => p.F.obj (H i) ⊗ p.G.obj (P i).obj.A) := by
  let := (hR.map p.G p.gg).1.1
  let := LocalModules.braidedFusion k (p.G.obj R) (hR.map p.G p.gg)
  let q := p.condenseRight R hR
  obtain ⟨L,lag,⟨d⟩⟩ := lift q
  exact Z.lift_lagrangian_blocks (p.G.obj R) (hR.map p.G p.gg)
    (fun i => q.F.obj (H i) ⊗ q.G.obj (P i)) _
    (fun i => p.condenseRight_forget R hR (H i) (P i)) L lag d

/-- Lifting a pure-tensor decomposition through both condensations. This
form allows arbitrary labels and multiplicities on the local side. -/
theorem lift_lagrangian (A : X.C) [MonObj A] (hA : IsConnectedEtaleAlgebraObject k A)
    (R : Y.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject k R)
    (H : I → LocalModules A) (P : I → LocalModules R)
    (lift : ∀ {T : Model k} (q : Product (X.condense A hA) (Y.condense R hR) T),
      ∃ L : Mon T.C, IsLagrangianAlgebra k L.X ∧
        Nonempty (L.X ≅ ⨁ fun i => q.F.obj (H i) ⊗ q.G.obj (P i))) :
    ∃ L : Mon Z.C, IsLagrangianAlgebra k L.X ∧
      Nonempty (L.X ≅ ⨁ fun i => p.F.obj (H i).obj.A ⊗ p.G.obj (P i).obj.A) := by
  let := (hA.map p.F p.ff).1.1
  let := LocalModules.braidedFusion k (p.F.obj A) (hA.map p.F p.ff)
  let q := p.condenseLeft A hA
  obtain ⟨L,lag,⟨d⟩⟩ := q.lift_lagrangian_right R hR H P lift
  exact Z.lift_lagrangian_blocks (p.F.obj A) (hA.map p.F p.ff)
    (fun i => q.F.obj (H i) ⊗ q.G.obj (P i).obj.A) _
    (fun i => p.condenseLeft_forget A hA (H i) (P i).obj.A) L lag d

end Product
end CatLib.Witt
