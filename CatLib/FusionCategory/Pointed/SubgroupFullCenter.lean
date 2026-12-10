module

public import CatLib.FusionCategory.Center.FullCenterLagrangian
public import CatLib.FusionCategory.LagrangianMorphisms
public import CatLib.FusionCategory.Pointed.SubgroupEmbedding
public import CatLib.FusionCategory.Pointed.SubgroupModules
public import CatLib.TensorCategory.Module.FullCenterRestriction

/-! # Lagrangian algebras of the twisted graded center

For L Lagrangian, choose a component of the right U(L)-modules. It has
a subgroup model C_A, A = k_ψ[H]. Restricting the central L-action to
this component gives an algebra map L → Z(A) between Lagrangian algebras,
which is automatically invertible. See Davydov and Simmons, *On Lagrangian
algebras in group-theoretical braided fusion categories*, §2.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped CategoryTheory.Obj Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid FusionCategory.center

section
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [FusionCategory k C] {L : Center C} [MonObj L]

/-- For L connected étale, the right U(L)-modules form a nonzero semisimple
module category. In particular the regular module contains a simple summand. -/
theorem IsConnectedEtaleAlgebraObject.underlying_modules (hL : IsConnectedEtaleAlgebraObject k L) :
    (∀ m : RightModules ((Center.forget C).obj L), IsFiniteSemisimple m) ∧
      Nonempty (SimpleClass (RightModules ((Center.forget C).obj L))) := by
  let U := Center.forget C
  have ss := RightModules.semisimple_of_fusion k (hL.1.2.map U L)
  let m := RightModules.regular (U.obj L)
  refine ⟨ss, (ss m).nonempty_simpleClass ?_⟩
  intro z
  apply hL.not_isZero
  apply IsZero.of_epi_eq_zero (𝟙 L)
  apply Center.ext
  exact congrArg (fun f : m ⟶ m => f.f) (z.eq_of_src (𝟙 m) 0)

namespace IsLagrangianAlgebra

/-- The module category of U(L) is nonzero semisimple for every Lagrangian L. -/
theorem underlying_modules (hL : IsLagrangianAlgebra k L) :
    (∀ m : RightModules ((Center.forget C).obj L), IsFiniteSemisimple m) ∧
      Nonempty (SimpleClass (RightModules ((Center.forget C).obj L))) :=
  hL.1.underlying_modules

/-- A fully faithful C-linear embedding C_A → C_{U(L)} exhibits L ≅ Z(A)
whenever Z(A) is Lagrangian. The map restricts the L-action to C_A. -/
def restrictIso [IsCommMonObj L] (hL : IsLagrangianAlgebra k L) {A : C} [MonObj A]
    (P : FullCenter A) (hP : IsLagrangianAlgebra k P.obj)
    (F : RightModules A ⥤ RightModules ((Center.forget C).obj L)) [F.LeftLinear C]
    [F.Full] [F.Faithful] : Mon.mk L ≅ Mon.mk P.obj := by
  let := hL.isIso hP (P.restrictHom L F)
  exact Mon.mkIso' (asIso (P.restrictHom L F))
end IsLagrangianAlgebra
end

namespace TwistedGradedVec
open GradedVec.SubgroupAlgebra
universe u
variable {G k : Type u} [Group G] [Finite G] [Field k] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω)
    (H : Subgroup G) (ψ : H → H → kˣ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "T" => TwistedGradedVec ω h
local notation "A" => Mon.X (algebra H (Set.toFinite _) ψ hψ h)

/-- The full center Z(k_ψ[H]) of the twisted subgroup algebra, as an
algebra in Z(Vec_G^ω). -/
abbrev subgroupFullCenter : Mon (Center T) := Mon.mk (FullCenter.ofFusion k A).obj

/-- Each subgroup H with dψ = (ω|H)⁻¹ gives a connected étale algebra
of dimension |G| in Z(Vec_G^ω). -/
theorem subgroupFullCenter_lagrangian :
    IsLagrangianAlgebra k (subgroupFullCenter h H ψ hψ).X := by
  let : Simple (RightModules.regular A) := simple_regular H (Set.toFinite _) ψ h hψ
  let : Nonempty (SimpleClass (RightModules A)) := ⟨SimpleClass.of (RightModules.regular A)⟩
  have m := semisimple_indecomposable h H ψ hψ
  exact FullCenter.lagrangian k (FullCenter.ofFusion k A) m.1 m.2

/-- Every Lagrangian L in the twisted graded center is isomorphic as an
algebra to Z(k_ψ[H]) for some H ≤ G and dψ = (ω|H)⁻¹. -/
theorem exists_subgroupFullCenter (L : Mon (Center T)) (hL : IsLagrangianAlgebra k L.X) :
    ∃ (K : Subgroup G) (φ : K → K → kˣ) (hφ : IsSubgroupAlgebraCochain ω K φ),
      Nonempty (L ≅ subgroupFullCenter h K φ hφ) := by
  let := hL.1.1.1
  let : FiniteAbelianCategory k (RightModules ((Center.forget T).obj L.X)) :=
    RightModules.finiteAbelian k ((Center.forget T).mapMon.obj L)
  obtain ⟨ss,⟨s⟩⟩ := hL.underlying_modules
  obtain ⟨K,φ,hφ,F,full,faithful,_⟩ := exists_subgroupEmbedding ω h ss s
  let B := algebra K (Set.toFinite _) φ hφ h
  exact ⟨K,φ,hφ,⟨hL.restrictIso (FullCenter.ofFusion k B.X)
    (subgroupFullCenter_lagrangian h K φ hφ) F.toFunctor⟩⟩

end TwistedGradedVec
end CatLib
