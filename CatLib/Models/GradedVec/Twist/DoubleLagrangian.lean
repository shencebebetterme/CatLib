/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:08:11 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.SubgroupFullCenter
public import CatLib.Models.GradedVec.Twist.DoubleFusion

/-! # Lagrangian algebras of the twisted quantum double

The subgroup models Z(k_ψ[H]) are transported to actual finite right
D^ω(G)-modules by the braided center equivalence. An algebra is Lagrangian
precisely when it is isomorphic to one of these models.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory FusionCenter TwistedGradedVec
open scoped CategoryTheory.Obj Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "E" => braidedCenterEquivalence h n

/-- The algebra in Repᵣ(D^ω(G)) corresponding to Z(k_ψ[H]). Its product
is the tensor comparison followed by the image of the full-center product. -/
abbrev subgroupLagrangian : Mon (Rep h n) :=
  (E).functor.mapMon.obj (subgroupFullCenter h H ψ hψ)

/-- The model attached to (H,ψ) is Lagrangian, of FP dimension |G|. -/
theorem subgroupLagrangian_lagrangian :
    IsLagrangianAlgebra k (subgroupLagrangian h n H ψ hψ).X :=
  (subgroupFullCenter_lagrangian h H ψ hψ).map (E)

omit [CharZero k] in
/-- Morita equivalent subgroup algebras give isomorphic Lagrangian algebras
in Repᵣ(D^ω(G)), by applying the braided equivalence to Z(A) ≅ Z(B). -/
theorem subgroupLagrangian_iso_of_morita (K : Subgroup G) (φ : K → K → kˣ)
    (hφ : IsSubgroupAlgebraCochain ω K φ)
    (mor : AlgebraMoritaEquivalent
      (GradedVec.SubgroupAlgebra.algebra H (Set.toFinite _) ψ hψ h)
      (GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) φ hφ h)) :
    Nonempty (subgroupLagrangian h n H ψ hψ ≅ subgroupLagrangian h n K φ hφ) := by
  let A := GradedVec.SubgroupAlgebra.algebra H (Set.toFinite _) ψ hψ h
  let B := GradedVec.SubgroupAlgebra.algebra K (Set.toFinite _) φ hφ h
  obtain ⟨i⟩ := FullCenter.algebraIso_of_morita (FullCenter.ofFusion k A.X)
    (FullCenter.ofFusion k B.X) mor
  exact ⟨(E).functor.mapMon.mapIso ((CommMon.forget₂Mon _).mapIso i)⟩

/-- The Lagrangian algebras of the double are exactly the images of
Z(k_ψ[H]) for H ≤ G and dψ = (ω|H)⁻¹, up to algebra isomorphism. -/
theorem lagrangian_iff_subgroup (L : Mon (Rep h n)) :
    IsLagrangianAlgebra k L.X ↔
      ∃ (K : Subgroup G) (φ : K → K → kˣ) (hφ : IsSubgroupAlgebraCochain ω K φ),
        Nonempty (L ≅ subgroupLagrangian h n K φ hφ) := by
  constructor
  · intro lag
    obtain ⟨A,back,⟨i⟩⟩ := IsLagrangianAlgebra.exists_preimage (k := k) (E) (B := L) lag
    obtain ⟨K,φ,hφ,⟨e⟩⟩ := exists_subgroupFullCenter h A back
    exact ⟨K,φ,hφ,⟨i ≪≫ (E).functor.mapMon.mapIso e⟩⟩
  · rintro ⟨K,φ,hφ,⟨e⟩⟩
    let i : (subgroupLagrangian h n K φ hφ).X ≅ L.X := (Mon.forget _).mapIso e.symm
    let : IsMonHom i.hom := e.inv.isMonHom_hom
    exact (subgroupLagrangian_lagrangian h n K φ hφ).of_iso i

end CatLib.TwistedDouble
