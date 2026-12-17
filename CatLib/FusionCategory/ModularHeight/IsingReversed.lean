/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:37:27 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.IsingPairReverse
public import CatLib.FusionCategory.ModularHeight.IsingCondense

/-! # Reversal of the positive charge and the local Ising columns -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory FusionCenter Witt
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X : Witt.Model ℂ} {r : RibbonStructure X.C} (hr : PositiveRibbon r)

include hr in
/-- Reversing the braiding conjugates the positive Gauss sum. -/
theorem reverse_charge [Fintype (SimpleClass X.C)] :
    multiplicativeCentralCharge (reverseRibbon (X := X) r) =
      conj (multiplicativeCentralCharge r) := by
  have hs := reverse_positive (X := X) hr
  let s := reverseRibbon (X := X) r
  have tw (i : SimpleClass X.C) : twistScalar ℂ s i = conj (twistScalar ℂ r i) := by
    rw [← Complex.inv_eq_conj (ribbonTwist_norm_one r i)]
    exact smul_left_injective ℂ (id_nonzero i.rep)
      ((twistScalar_smul_id ℂ s i).trans
        (reverse_twist (X := X) (twistScalar_smul_id ℂ r i).symm (Vafa.twistUnit ℂ r i).ne_zero))
  have g : ribbonGaussSum s = conj (ribbonGaussSum r) := by
    rw [ribbonGaussSum,ribbonGaussSum,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,map_pow,hr i,hs i,tw,Complex.conj_ofReal]
  rw [multiplicativeCentralCharge,multiplicativeCentralCharge,g,map_div₀,Complex.conj_ofReal,
    Complex.norm_conj]

variable (K : X.C) [MonObj K] (hK : IsConnectedEtaleAlgebraObject ℂ K) {z : ℂ}

/-- For each Ising branch, record its inherited twist, squared norm
and, on the two lines, the dimension of the vacuum. -/
theorem ising_rows (prim : IsPrimitiveRoot z 16)
    (n : IsingNumbering (X.condense K hK) (localPositiveRibbon (X := X) hr K hK) z) :
    let P := fun i => (n.e i).rep.obj.A
    Nonempty (P 0 ≅ K) ∧
    (∀ i, r.θ.hom.app (P i) = (![1,-1,z] i : ℂ) • 𝟙 (P i)) ∧
    (∀ i, Module.finrank ℂ (P i ⟶ P i) = Module.finrank ℂ (K ⟶ K)) ∧
    fusionFPDim ℂ (P 1) = fusionFPDim ℂ K := by
  let := hK.1.1
  let := LocalModules.braidedFusion ℂ K hK
  let := (LocalModules.braidedFusion ℂ K hK).rigid
  let e : Fin 3 ≃ SimpleClass (LocalModules K) := n.e
  let P := fun i => (e i).rep.obj.A
  have tw (i) : r.θ.hom.app (P i) = (![1,-1,z] i : ℂ) • 𝟙 (P i) := by
    let s : RibbonStructure (LocalModules K) := localPositiveRibbon (X := X) hr K hK
    have h : s.θ.hom.app (e i).rep = (![1,-1,z] i : ℂ) • 𝟙 (e i).rep := by
      rw [← twistScalar_smul_id ℂ, show twistScalar ℂ s (e i) = _ from n.twist i]
    have q := congrArg (LocalModules.forget K).map h
    rw [Functor.map_smul] at q
    exact q
  have sep (i j) (ne : i ≠ j) : Module.finrank ℂ (P i ⟶ P j) = 0 :=
    hom_zero_of_scalar_ne r.θ.hom (tw i) (tw j) ((ising_twist_injective prim).ne ne)
  let u : (e 0).rep ≅ 𝟙_ (LocalModules K) :=
    eqToIso (congrArg SimpleClass.rep n.unit) ≪≫ fusionUnitClassRepIso ℂ
  let v : P 0 ≅ K := (LocalModules.forget K).mapIso u
  refine ⟨⟨v⟩,tw,?_,?_⟩
  · intro i
    obtain ⟨S,comm,nz,_⟩ := exists_branchGram X.nd K hK hr e 0 n.unit
    exact (norm_eq_of_separate P 0 S comm nz sep i).trans
      (Linear.homCongr ℂ v v).finrank_eq
  · exact (LocalModules.fpDim_carrier ℂ K hK (e 1).rep).trans
      ((congrArg (fusionFPDim ℂ K * ·) (fusionFPDim_rep_of_invertible ℂ (e 1)
        n.fermion.invertible)).trans (mul_one _))

/-- A row calculation in the ambient category yields a coefficient table
for the simples of the local category. -/
theorem ising_table_of_half [Fintype (SimpleClass X.C)]
    (ch : multiplicativeCentralCharge r = z) (prim : IsPrimitiveRoot z 16)
    (half : fusionGlobalFPDim (C := X.C) ℂ = (2 * fusionFPDim ℂ K) ^ 2)
    {ι : Type*} (ℓ : ι → X.C) (T : Fin 3 → ι → ℕ)
    (table : ∀ P : Fin 3 → X.C, Nonempty (P 0 ≅ K) →
      (∀ i, r.θ.hom.app (P i) = (![1,-1,z] i : ℂ) • 𝟙 (P i)) →
      (∀ i, Module.finrank ℂ (P i ⟶ P i) = Module.finrank ℂ (K ⟶ K)) →
      fusionFPDim ℂ (P 1) = fusionFPDim ℂ K →
      ∀ i a, Module.finrank ℂ (ℓ a ⟶ P i) = T i a) :
    ∃ n : IsingNumbering (X.condense K hK) (localPositiveRibbon (X := X) hr K hK) z,
      ∀ i a, Module.finrank ℂ (ℓ a ⟶ (n.e i).rep.obj.A) = T i a := by
  obtain ⟨_,⟨n⟩⟩ := ising_numbering_of_half (X := X) hr K hK ch prim half
  obtain ⟨v,tw,norm,fp⟩ := ising_rows (X := X) hr K hK prim n
  exact ⟨n,table (fun i => (n.e i).rep.obj.A) v tw norm fp⟩

end CatLib.ModularHeight
