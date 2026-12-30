/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology cc485809, R1535 and R1537, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Homological.CentralQuotient.Reduce

/-! # Cyclic presentations after restriction of scalars

For a presentation over B, restriction to A gives a canonical comparison
of the kernels. This part of the two degree-two class constructions needs
neither centrality nor normality of the quotient generator.
-/

@[expose] public section
noncomputable section
namespace ModuleCat

open CategoryTheory
universe u
variable {A B : Type u} [Ring A] [Ring B] (π : A →+* B)
  {X : ModuleCat.{u} B} (g : ModuleCat.of B B ⟶ X)

/-- Evaluate the chosen generator on elements of the source ring. -/
abbrev cyclicCover : ModuleCat.of A A ⟶ (ModuleCat.restrictScalars π).obj X :=
  ModuleCat.ringMap π ≫ (ModuleCat.restrictScalars π).map g

abbrev cyclicCoverKer : ModuleCat.{u} A :=
  ModuleCat.of A (LinearMap.ker (cyclicCover π g).hom)

abbrev cyclicBaseKer : ModuleCat.{u} B :=
  ModuleCat.of B (LinearMap.ker g.hom)

/-- The induced map from the restricted presentation kernel to the original one. -/
def cyclicKernelMap : cyclicCoverKer π g ⟶ (ModuleCat.restrictScalars π).obj (cyclicBaseKer g) :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars π).obj (cyclicBaseKer g))
    { toFun := fun x => (⟨π x.1, x.2⟩ : LinearMap.ker g.hom)
      map_add' := fun _ _ => Subtype.ext (map_add π _ _)
      map_smul' := fun a x => Subtype.ext (map_mul π a x.1) }

theorem mem_cyclicCoverKer {z : A} (hz : π z = 0) :
    z ∈ LinearMap.ker (cyclicCover π g).hom := by
  change g (π z) = 0
  rw [hz, map_zero]

theorem cyclicCoverKer_regular {z : A} (hz : ∀ a, z * a = 0 → a = 0)
    (x : cyclicCoverKer π g) (hx : z • x = 0) : x = 0 :=
  Subtype.ext (hz _ (congrArg Subtype.val hx))

end ModuleCat
