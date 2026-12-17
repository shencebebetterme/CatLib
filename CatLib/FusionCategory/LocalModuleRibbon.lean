/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 01:43:58 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleFusion
public import CatLib.TensorCategory.Ribbon.LaxDescent
public import CatLib.TensorCategory.Ribbon.Hierarchy

/-! # Ribbon structure after condensation

For a connected étale algebra with `θ_A = id`, the ambient ribbon twist
induces a ribbon twist on local modules. A nonzero form `A ⟶ 𝟙` tests
duality against the quotient `U(Mᘁ) ⊗ U(M) ⟶ U(Mᘁ ⊗_A M)`.
See Kirillov and Ostrik, *On a q-analog of McKay correspondence*, §3.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]

/-- If the tensor unit occurs in `A`, semisimplicity supplies a nonzero
form `A ⟶ 𝟙`. Every nonzero inclusion `𝟙 ⟶ A` has a retraction. -/
theorem exists_nonzero_form_of_unit {A : C} (h : 0 < Module.finrank k (𝟙_ C ⟶ A)) :
    ∃ ℓ : A ⟶ 𝟙_ C, ℓ ≠ 0 := by
  let : Nontrivial (𝟙_ C ⟶ A) := Module.nontrivial_of_finrank_pos h
  obtain ⟨f, hf⟩ := exists_ne (0 : 𝟙_ C ⟶ A)
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Mono f := mono_of_nonzero_from_simple hf
  let : Projective (𝟙_ C) := MultifusionCategory.projective_simple k _
  let : Injective (𝟙_ C) := injective_of_projective (𝟙_ C)
  refine ⟨Injective.factorThru (𝟙 _) f, fun z => id_nonzero (𝟙_ C) ?_⟩
  simpa only [z, comp_zero] using (Injective.comp_factorThru (𝟙 _) f).symm

namespace LocalModules
variable [IsAlgClosed k] [BraidedCategory C] (A : C) [MonObj A]
  (h : IsConnectedEtaleAlgebraObject k A)
set_option backward.isDefEq.respectTransparency false

/-- For a connected étale algebra with trivial twist, the ribbon twist on
`C_A⁰` has underlying component `θ_{U(M)}` and satisfies `θ_{Mᘁ} = (θ_M)ᘁ`. -/
def ribbon (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A) :
    letI := braidedFusion k A h
    RibbonStructure (LocalModules A) := by
  letI := h.1.1
  letI := braidedFusion k A h
  letI := (braidedFusion k A h).rigid
  letI : Simple (𝟙_ (LocalModules A)) := FusionCategory.simpleUnit k
  letI : Projective (𝟙_ (LocalModules A)) := MultifusionCategory.projective_simple k _
  letI (X Y : LocalModules A) : Epi (Functor.LaxMonoidal.μ (forget A) X Y) := by
    rw [forget_tensorator]
    infer_instance
  let t := twist A r.toBraidingTwist ht
  refine ⟨t, ?_⟩
  obtain ⟨ℓ, hℓ⟩ := exists_nonzero_form_of_unit k
    (show 0 < Module.finrank k (𝟙_ C ⟶ A) by rw [h.2]; decide)
  exact t.isRibbon_of_laxMonoidal (forget A) ℓ hℓ r (fun _ => rfl)

/-- Condensing a connected étale algebra with `θ_A = id` gives the
premodular category `(C_A⁰, ⊗_A, c̄, θ)`. -/
@[instance_reducible] def premodular (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A) :
    PremodularCategory k (LocalModules A) := by
  letI := braidedFusion k A h
  exact PremodularCategory.ofRibbon k (ribbon k A h r ht)

end LocalModules
end CatLib
