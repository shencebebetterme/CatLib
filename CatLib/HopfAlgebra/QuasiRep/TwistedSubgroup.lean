/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:03:19 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.SubgroupGauge
public import CatLib.TensorCategory.Module.FiberDual.CofreeLine

/-! # The twisted subgroup algebra of a finite group scheme -/

@[expose] public section
noncomputable section
namespace CatLib.CoordinateCocycle.Trivialization
open CategoryTheory MonoidalCategory MonObj FiniteModuleRep TensorProduct QuasiBialgebra WithConv
open scoped RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4096
universe u
variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] [FiniteDimensional k B]
    {ω : CoordinateCocycle k A} {f : A →ₐc[k] B} (t : ω.Trivialization f)
local notation "incl" => restrict k f.toAlgHom
local notation "U" => cofree k B

/-- The algebra k^ψ[H] in Coh(G,ω) for the chosen normalized cochain. -/
def algebra :
    letI := ω.quasi.monoidalCategory
    Mon (FiniteModuleRep k A) := by
  let := ω.quasi.monoidalCategory
  let := t.monoidal
  exact (incl).mapMon.obj (Standard.convolution k B)

local notation "m" => ModuleInternalHom.composition (Standard.cofreeLine k B)
    (Standard.cofreeLine k B) (Standard.cofreeLine k B)

theorem twisted_pair (p q : Module.Dual k B) (x : B) (J : B ⊗[k] B) :
    (show Module.Dual k B from (m).hom.hom
      ((U).tensorAction (U) J (p ⊗ₜ[k] q))) x =
      FiniteDual.pair p q (Coalgebra.comul (R:=k) x * J) := by
  induction J with
  | add a b ha hb =>
    rw [map_add,LinearMap.add_apply,map_add,mul_add,map_add,← ha,← hb]
    rfl
  | tmul a b =>
    rw [tensorAction_tmul,TensorProduct.map_tmul,
      Standard.convolution_mul k B ((U).ρ a p) ((U).ρ b q),← QuantumDouble.pair_comul]
    generalize Coalgebra.comul (R:=k) x = v
    induction v with
    | add _ _ ha hb => rw [add_mul,map_add,map_add,ha,hb]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      rfl

/-- The product is dual to x ↦ Δ(x) ψ⁻¹. -/
theorem algebra_mul (p q : Module.Dual k B) (x : B) :
    letI := ω.quasi.monoidalCategory
    (show Module.Dual k B from μ[t.algebra.X].hom.hom (p ⊗ₜ[k] q)) x =
      FiniteDual.pair p q (Coalgebra.comul (R:=k) x * t.twist.J.val) :=
  twisted_pair p q x t.twist.J.val

theorem algebra_one :
    letI := ω.quasi.monoidalCategory
    (show Module.Dual k B from η[t.algebra.X].hom.hom (1:k)) = Coalgebra.counit (R:=k) :=
  Standard.convolution_one k B

end CatLib.CoordinateCocycle.Trivialization
