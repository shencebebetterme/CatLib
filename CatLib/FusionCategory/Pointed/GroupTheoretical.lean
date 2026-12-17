/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:08:56 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SubgroupModules
public import CatLib.FusionCategory.SemisimpleRelativeDeligne
public import CatLib.FusionCategory.BimoduleMorita

/-! # Group-theoretical fusion categories

For a finite group G, an associator ω, a subgroup H, and dψ = (ω|H)⁻¹,
C(G,ω,H,ψ) is the category of k_ψ[H]-bimodules in Vec_G^ω. Its tensor is
the relative tensor product and its unit is the regular bimodule. See
Ostrik, *Module categories over the Drinfeld double of a finite group*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
open GradedVec.SubgroupAlgebra
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] [Finite G] {ω : G → G → G → kˣ}
  (hω : IsAssociatorCocycle ω) (H : Subgroup G) (ψ : H → H → kˣ)
  (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "A" => algebra H (Set.toFinite _) ψ hψ hω

/-- The objects of C(G,ω,H,ψ) are actual k_ψ[H]-bimodules. -/
abbrev GroupTheoreticalCategory := Bimod (A) (A)

namespace GroupTheoreticalCategory
variable [IsAlgClosed k] [CharZero k]

/-- The subgroup algebra is separable in characteristic zero, since its
category of right modules is semisimple. -/
theorem separable : IsSeparableAlgebraObject (A).X :=
  (RightModules.separable_iff_semisimple k (A)).mpr (semisimple_indecomposable hω H ψ hψ).1

/-- The relative product P ⊗_{k_ψ[H]} Q makes the subgroup bimodules a
fusion category over an algebraically closed field of characteristic zero. -/
instance fusion : FusionCategory k (GroupTheoreticalCategory hω H ψ hψ) := by
  let : Simple (RightModules.regular (A).X) := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Nonempty (SimpleClass (RightModules (A).X)) := ⟨SimpleClass.of (RightModules.regular (A).X)⟩
  exact bimoduleFusion k (A) (separable hω H ψ hψ) (semisimple_indecomposable hω H ψ hψ).2

/-- Duals for the relative tensor product are those of the constructed fusion structure. -/
instance rigid : RigidCategory (GroupTheoreticalCategory hω H ψ hψ) := (fusion hω H ψ hψ).rigid

/-- The module category of k_ψ[H] gives a braided equivalence from the center
of C(G,ω,H,ψ) to the center of Vec_G^ω. -/
def centerEquivalence :
    LinearBraidedEquivalence k (Center (GroupTheoreticalCategory hω H ψ hψ)) (Center (TwistedGradedVec ω hω)) := by
  let : Simple (RightModules.regular (A).X) := simple_regular H (Set.toFinite _) ψ hω hψ
  let : Nonempty (SimpleClass (RightModules (A).X)) := ⟨SimpleClass.of (RightModules.regular (A).X)⟩
  exact bimoduleCenterEquivalence k (A) (separable hω H ψ hψ) (semisimple_indecomposable hω H ψ hψ).2

/-- The constructed category satisfies CatLib's intrinsic group-theoretical
predicate, with pointed Morita partner Vec_G^ω. -/
theorem isGroupTheoretical : IsGroupTheoreticalFusion k (GroupTheoreticalCategory hω H ψ hψ) := by
  let E := centerEquivalence hω H ψ hψ
  refine ⟨⟨TwistedGradedVec ω hω⟩, TwistedGradedVec.pointed ω hω, E.equiv, ⟨E.braided⟩, ?_⟩
  intro X Y r f g t h
  have eq : t = r • f + g := Center.ext _ _ h
  rw [eq, E.equiv.functor.map_add, E.equiv.functor.map_smul]
  rfl

end GroupTheoreticalCategory
end CatLib
