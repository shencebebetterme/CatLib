/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 06:10:34 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TwistedLocalDegree
public import CatLib.FusionCategory.LocalModuleFusion
public import CatLib.FusionCategory.Grading.Adjoint

/-! # The grading read from twisted-locality on simple modules -/

@[expose] public section
noncomputable section
namespace CatLib.GaloisAlgebra
open CategoryTheory MonoidalCategory Limits RightModules
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C G : Type*} [Group G] [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : Mon C) (et : IsConnectedEtaleAlgebraObject k A.X)
    (ρ : G →* End A)

attribute [local instance] Abelian.hasFiniteBiproducts

/-- Once each simple module has a unique charge, twisted locality is exactly
the homogeneous component condition for the resulting fusion grading. -/
theorem exists_twistedLocalGrading :
    letI := fusion k A.X et
    letI := SimpleClass.fintype k (RightModules A.X)
    (∀ i : SimpleClass (RightModules A.X), ∃! g : G, IsTwistedLocal A ρ g i.rep) →
      ∃ γ : FusionGrading k (RightModules A.X) G, ∀ g M,
        γ.component k (RightModules A.X) g M ↔ IsTwistedLocal A ρ g M := by
  let := et.1.1
  let := rigid k A.X et.1.2
  let := fusion k A.X et
  let := SimpleClass.fintype k (RightModules A.X)
  intro charge
  let d := fun i => (charge i).exists.choose
  have hd (i) : IsTwistedLocal A ρ (d i) i.rep := (charge i).exists.choose_spec
  let γ : FusionGrading k (RightModules A.X) G := {
    degree := d
    mul_degree := fun i j l nz => by
      obtain ⟨f, hf⟩ := (fusion_coeff_ne_zero_iff k i j l).mp nz
      let : Mono f := mono_of_nonzero_from_simple hf
      let : Mono f.f := (rightModuleMonad A.X).forget.map_mono f
      exact (charge l).unique (hd l) (isTwistedLocal_of_mono A ρ f (isTwistedLocal_tensor A ρ (hd i) (hd j))) }
  refine ⟨γ, fun g M => ⟨fun homogeneous => ?_, fun m i ⟨f,hf⟩ => ?_⟩⟩
  · obtain ⟨n,v,⟨e⟩⟩ := (semisimple_of_fusion k et.1.2 M).exists_rep_decomposition
    let V (i : Fin n) := (v i).rep
    let U := (rightModuleMonad A.X).forget
    apply (cancel_mono (U.map e.hom)).mp
    apply (isLimitOfPreserves U (biproduct.isLimit V)).hom_ext
    rintro ⟨i⟩
    let p := e.hom ≫ biproduct.π V i
    have hg : d (v i) = g := homogeneous (v i) ⟨biproduct.ι V i ≫ e.inv, by
      intro z
      have zero : biproduct.ι V i = 0 := (cancel_mono e.inv).mp (by simpa using z)
      exact id_nonzero (V i) (by simpa [zero] using (biproduct.ι_π_self V i).symm)⟩
    have hi : IsTwistedLocal A ρ g (V i) := hg ▸ hd (v i)
    change ((_ ≫ M.a) ≫ e.hom.f) ≫ (biproduct.π V i).f = ((_ ≫ M.a) ≫ e.hom.f) ≫ (biproduct.π V i).f
    simp only [Category.assoc]
    change (doubleBraiding M.A A.X).hom ≫ M.a ≫ p.f = M.A ◁ actHom A ρ g⁻¹ ≫ M.a ≫ p.f
    rw [← RightModules.hom_comm A.X p, ← doubleBraiding_naturality_left_assoc, hi, whisker_exchange_assoc]
  · let : Mono f := mono_of_nonzero_from_simple hf
    let : Mono f.f := (rightModuleMonad A.X).forget.map_mono f
    exact (charge i).unique (hd i) (isTwistedLocal_of_mono A ρ f m)

end CatLib.GaloisAlgebra
