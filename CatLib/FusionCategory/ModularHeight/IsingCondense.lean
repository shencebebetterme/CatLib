/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:16:36 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingExtension
public import CatLib.FusionCategory.ModularHeight.BranchGram

/-! # Ising data on a half-dimensional extension at primitive charge -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {X : Witt.Model ℂ} {r : RibbonStructure X.C} (hr : PositiveRibbon r)
    (K : X.C) [MonObj K] (hK : IsConnectedEtaleAlgebraObject ℂ K) {z : ℂ}

theorem ising_twist_injective (prim : IsPrimitiveRoot z 16) :
    Function.Injective (![1,-1,z] : Fin 3 → ℂ) := by
  have n₁ : z ≠ 1 := prim.ne_one (by decide)
  have n₂ : z ≠ -1 := fun e => prim.pow_ne_one_of_pos_of_lt
    (by decide : (2 : ℕ) ≠ 0) (by decide) (by rw [e]; norm_num)
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [n₁,n₂,n₁.symm,n₂.symm]

/-- The positive ribbon on the local category of an étale algebra. -/
def localPositiveRibbon : letI := LocalModules.braidedFusion ℂ K hK
    RibbonStructure (LocalModules K) :=
  LocalModules.ribbon ℂ K hK r (hr.twist_eq_id hK)

/-- The condensed category has global dimension four and the same charge. -/
theorem ising_numbering_of_half [Fintype (SimpleClass X.C)]
    (ch : multiplicativeCentralCharge r = z) (prim : IsPrimitiveRoot z 16)
    (half : fusionGlobalFPDim (C := X.C) ℂ = (2 * fusionFPDim ℂ K) ^ 2) :
    letI := LocalModules.braidedFusion ℂ K hK
    letI := (LocalModules.braidedFusion ℂ K hK).rigid
    fusionGlobalFPDim (C := LocalModules K) ℂ = 4 ∧
    Nonempty (IsingNumbering (X.condense K hK) (localPositiveRibbon (X := X) hr K hK) z) := by
  let := hK.1.1
  let := LocalModules.braidedFusion ℂ K hK
  let := (LocalModules.braidedFusion ℂ K hK).rigid
  let := SimpleClass.fintype ℂ (LocalModules K)
  have dim : fusionGlobalFPDim (C := (X.condense K hK).C) ℂ = 4 := by
    change fusionGlobalFPDim (C := LocalModules K) ℂ = _
    rw [LocalModules.globalFPDim ℂ K hK X.nd, half, mul_pow, mul_div_cancel_right₀]
    · norm_num
    · exact pow_ne_zero _ (LocalModules.fpDim_pos_of_connectedEtale ℂ hK).ne'
  exact ⟨dim,isingNumbering_of_primitive (X := X.condense K hK)
    (LocalModules.positiveRibbon K hK hr)
    ((Witt.charge_local (X := X) K hK hr).trans ch) prim dim⟩

theorem ising_branches (prim : IsPrimitiveRoot z 16) (two : Module.finrank ℂ (K ⟶ K) = 2)
    (n : IsingNumbering (X.condense K hK) (localPositiveRibbon (X := X) hr K hK) z) :
    let e : Fin 3 ≃ SimpleClass (LocalModules K) := n.e
    let H := fun i => (e i).rep.obj.A
    (∀ i, r.θ.hom.app (H i) = (![1,-1,z] i : ℂ) • 𝟙 (H i)) ∧
    (∀ i j, i ≠ j → Module.finrank ℂ (H i ⟶ H j) = 0) ∧
    ∀ i, Module.finrank ℂ (H i ⟶ H i) = 2 := by
  let := hK.1.1
  let := LocalModules.braidedFusion ℂ K hK
  let := (LocalModules.braidedFusion ℂ K hK).rigid
  let e : Fin 3 ≃ SimpleClass (LocalModules K) := n.e
  let H := fun i => (e i).rep.obj.A
  have tw (i) : r.θ.hom.app (H i) = (![1,-1,z] i : ℂ) • 𝟙 (H i) := by
    let s : RibbonStructure (LocalModules K) := localPositiveRibbon (X := X) hr K hK
    have h : s.θ.hom.app (e i).rep = (![1,-1,z] i : ℂ) • 𝟙 (e i).rep := by
      rw [← twistScalar_smul_id ℂ, show twistScalar ℂ s (e i) = _ from n.twist i]
    have q := congrArg (LocalModules.forget K).map h
    rw [Functor.map_smul] at q
    exact q
  have sep (i j) (ne : i ≠ j) : Module.finrank ℂ (H i ⟶ H j) = 0 :=
    hom_zero_of_scalar_ne r.θ.hom (tw i) (tw j) ((ising_twist_injective prim).ne ne)
  refine ⟨tw,sep,?_⟩
  intro i
  obtain ⟨S,comm,nz,_⟩ := exists_branchGram X.nd K hK hr e 0 n.unit
  let u : (e 0).rep ≅ 𝟙_ (LocalModules K) :=
    eqToIso (congrArg SimpleClass.rep n.unit) ≪≫ fusionUnitClassRepIso ℂ
  let v : H 0 ≅ K := (LocalModules.forget K).mapIso u
  exact (norm_eq_of_separate H 0 S comm nz sep i).trans
    ((Linear.homCongr ℂ v v).finrank_eq.trans two)

/-- Construct an Ising extension from a primitive charge and the two
dimension constraints on the vacuum. -/
def isingExtensionOfNumbering (prim : IsPrimitiveRoot z 16) (two : Module.finrank ℂ (K ⟶ K) = 2)
    (dim : letI := LocalModules.braidedFusion ℂ K hK
           letI := (LocalModules.braidedFusion ℂ K hK).rigid
           fusionGlobalFPDim (C := LocalModules K) ℂ = 4)
    (n : IsingNumbering (X.condense K hK) (localPositiveRibbon (X := X) hr K hK) z) :
    IsingExtension X z z := by
  have data := ising_branches (X := X) hr K hK prim two n
  have tw := data.1
  have norm := data.2.2
  let F := n.factor (LocalModules.positiveRibbon K hK hr) dim
  refine ⟨K,hK,F,r,two,norm 1,norm 2,hr.twist_eq_id hK,?_,tw 2⟩
  exact (tw 1).trans (neg_one_smul ℂ _)

include hK hr in
theorem exists_ising_extension_of_half [Fintype (SimpleClass X.C)]
    (ch : multiplicativeCentralCharge r = z) (prim : IsPrimitiveRoot z 16)
    (half : fusionGlobalFPDim (C := X.C) ℂ = (2 * fusionFPDim ℂ K) ^ 2)
    (two : Module.finrank ℂ (K ⟶ K) = 2) :
    ∃ P : IsingExtension X z z,
    letI := LocalModules.braidedFusion ℂ P.K P.hK
    letI := (LocalModules.braidedFusion ℂ P.K P.hK).rigid
    fusionFPDim ℂ P.F.s ^ 2 = 2 := by
  obtain ⟨dim,⟨n⟩⟩ := ising_numbering_of_half (X := X) hr K hK ch prim half
  exact ⟨isingExtensionOfNumbering (X := X) hr K hK prim two dim n,n.spin_sq⟩

end CatLib.ModularHeight
