/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:42:26 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleRibbon
public import CatLib.FusionCategory.LocalTraceForm
public import CatLib.TensorCategory.Condensation.Contraction
public import CatLib.TensorCategory.Ribbon.LaxTrace
public import CatLib.TensorCategory.Ribbon.ScalarTrace
public import CatLib.TensorCategory.Pivotal.PivotalTensor

/-! # Ribbon traces of local modules

For a connected étale algebra with trivial twist and nonzero ribbon
dimension, forgetting the module structure multiplies the trace by
`dim(A)`. The formula concerns every endomorphism `f : M ⟶ M`.
See Kirillov and Ostrik, *On a q-analog of McKay correspondence and the
ADE classification of sl₂ conformal field theories*, Section 3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonObj Limits FusionCenter
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]

/-- The closed ribbon is the scalar trace times the unit identity. -/
theorem FusionCenter.ribbonTrace_asHom (r : RibbonStructure C) {M : C} (f : M ⟶ M) :
    (r.trace f).asHom = ribbonTrace k r M f • 𝟙 _ :=
  quantumDimension_asHom k (f ≫ r.θ.hom.app M ≫ (drinfeldIso M).hom)

namespace LocalModules
open RightModules
variable [IsAlgClosed k] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (r : RibbonStructure C)
    (ht : r.θ.hom.app A = 𝟙 A) (hn : ribbonTrace k r A (𝟙 A) ≠ 0)

include hn in
/-- Forgetting a local module endomorphism scales the trace by `dim(A)`.
The ribbon structure on the source of `forget A` is the descended one. -/
theorem ribbonTrace_forget (M : LocalModules A) (f : M ⟶ M) :
    letI := braidedFusion k A h
    ribbonTrace k r M.obj.A ((forget A).map f) =
      ribbonTrace k r A (𝟙 A) * ribbonTrace k (ribbon k A h r ht) M f := by
  let := h.1.1
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let S := ribbon k A h r ht
  have tr : (leftQuantumTrace (drinfeldIso A).hom).asHom = (r.trace (𝟙 A)).asHom := by
    change _ = (leftQuantumTrace (𝟙 A ≫ r.θ.hom.app A ≫ (drinfeldIso A).hom)).asHom
    rw [ht,Category.id_comp,Category.id_comp]
  have nz : (leftQuantumTrace (drinfeldIso A).hom).asHom ≠ 0 := by
    rw [tr]
    intro z
    apply hn
    change (TensorCategory.unitEndEquiv C k).symm (r.trace (𝟙 A)) = 0
    rw [show r.trace (𝟙 A) = 0 from End.ext z,map_zero]
  obtain ⟨t,s,h₀,hs,split,counit⟩ := FrobeniusPairing.exists_normalized_trace k h nz
  let i := (rightModuleSeparation s hs split).freeRetract M.obj
  let N := (Mᘁ : LocalModules A)
  let j := tensorSection M.obj N.obj i.i
  have hj : j ≫ Functor.LaxMonoidal.μ (forget A) M N = 𝟙 _ := by
    rw [forget_tensorator]
    exact section_quotient _ _ i.i (congrArg Monad.Algebra.Hom.f i.retract)
  have hi : i.i.f ≫ M.obj.A ◁ t ≫ (ρ_ M.obj.A).hom = 𝟙 _ :=
    liftMap_counit M.obj t s hs split counit
  have eq := S.trace_laxBraided r (forget A) M t j hj
    (tensorSection_contraction M N M t i.i hi (ε_ M N)) rfl f
  have hu : Functor.LaxMonoidal.ε (forget A) = η[A] := by
    change ((η[A] ≫ (𝟙 _ ≫ 𝟙 _)) ≫ 𝟙 _) = η[A]
    simp
  erw [hu, ribbonTrace_asHom k S, Functor.map_smul, (forget A).map_id,
    Linear.smul_comp, Category.id_comp, Linear.comp_smul, h₀, tr, ribbonTrace_asHom k r (𝟙 A),
    smul_smul, mul_comm] at eq
  have hunit : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  apply smul_left_injective k (id_nonzero (𝟙_ C))
  exact (ribbonTrace_asHom k r _).symm.trans eq

end LocalModules
end CatLib
