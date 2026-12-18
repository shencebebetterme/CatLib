/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:06:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicResidue
public import CatLib.FusionCategory.Frobenius.CubicFactor

/-! # A splitting test from two fusion products

Only the two specified rows are required. They occur, for instance,
in any fusion subcategory realizing the even level-five table.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
namespace PrimeOrbit
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
local notation "g" => Nat.card (fusionUniversalGradingGroup ℂ C)
variable {n : ℕ} {x y z a b : SimpleClass C}
open Module
variable {V : Set (SimpleClass C)} {l : ℕ} {K : Type} [Field K] {χ : SimpleClass C → K}
open RankThree

def CubicPair (a b : I) : Prop :=
  product b b = single (fusionUnitClass ℂ) + single a ∧ product a b = single a + single b

theorem cubicPair_of_subcategory (S : ClosedSimpleClasses ℂ C)
    (e : Fin 3 ≃ SimpleClass S.Category)
    (table : categoryTable ℂ e = selfDualTable 1 1 1 0) :
    CubicPair (S.simpleEquiv (e 1)).val (S.simpleEquiv (e 2)).val := by
  let := SimpleClass.fintype ℂ S.Category
  have unit : e 0 = fusionUnitClass ℂ := by
    have h := (categoryTable_laws ℂ e).1 0 0
    rw [table,((selfDualTable_laws 1 1 1 0).mpr (by decide)).2.1] at h
    by_contra ne
    simp [Equiv.symm_apply_eq,Ne.symm ne] at h
  let t := e.trans S.simpleEquiv
  have u : (t 0).val = fusionUnitClass ℂ := by
    change (S.simpleEquiv (e 0)).val = _
    rw [unit,S.unit_label]
  have p (i j : Fin 3) :
      product (t i).val (t j).val =
        ∑ k, (selfDualTable 1 1 1 0 i j k : ℤ) • single (t k).val := by
    funext w
    by_cases hw : S.mem w
    · obtain ⟨k,hk⟩ := t.surjective ⟨w,hw⟩
      rw [← show (t k).val = w from congrArg Subtype.val hk,Finset.sum_apply,sum_eq_single k]
      · simp only [single,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,← table,
          categoryTable,S.multiplicity]
        rfl
      · intro r _ ne
        have diff : (t k).val ≠ (t r).val := fun eq => ne (t.injective (Subtype.ext eq.symm))
        simp [single,Pi.single_eq_of_ne diff]
      simp
    have zero : N (t i).val.rep (t j).val.rep w.rep = 0 := by
      by_contra ne
      exact hw ((closed_labels S).mul (t i).2 (t j).2
        ((Perron.occurs ..).mpr (by unfold Perron.N; exact_mod_cast ne)))
    rw [product,zero,Nat.cast_zero,Finset.sum_apply]
    symm
    apply sum_eq_zero
    intro r _
    have diff : w ≠ (t r).val := fun eq => hw (eq.symm ▸ (t r).2)
    simp [single,Pi.single_eq_of_ne diff]
  change CubicPair (t 1).val (t 2).val
  exact ⟨by simpa [Fin.sum_univ_three,selfDualTable,u] using p 2 2,
    by simpa [Fin.sum_univ_three,selfDualTable] using p 1 2⟩

theorem CubicPair.poly (pair : CubicPair a b) (c : ResidueCharacter V χ) :
    χ b^3 - χ b^2 - 2 * χ b + 1 = 0 := by
  have ev (i j : I) : value χ (product i j) = χ i * χ j := by
    simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast] using (c.mul i j).symm
  have u := ev b b
  have v := ev a b
  rw [pair.1,map_add,value_single,value_single,c.unit] at u
  rw [pair.2,map_add,value_single,value_single] at v
  linear_combination (1-χ b)*u-v

theorem Test.allowedSeven (t : Test V l) (out : x ∉ V)
    (small : (univ.filter (· ∈ piece C (n+1) x)).card ≤ 3) (pair : CubicPair a b) :
    AllowedSeven l := by
  obtain ⟨L,f,fin,ch,ψ,c⟩ := t.shared
  let hp : Fact l.Prime := ⟨t.prime⟩
  have period := t.triple_period c out small b
  apply allowedSeven_of_cubic (l := l) (pair.poly c) (if l = 2 then 1 else n+2)
  by_cases h : l = 2 <;> simpa [h] using period

variable (p : PivotalStructure C) (hs : p.IsSpherical)
include hs in
theorem of_cubic_minor (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (small : (univ.filter (· ∈ piece C (n+1) x)).card ≤ 3) (pair : CubicPair a b)
    {m : ℤ} (minor : Minor x m) (exclude : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m → ¬ AllowedSeven q) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ (s x)) := by
  by_contra fail
  obtain ⟨A,c,f,w,hw,hx⟩ := Residue.of_failure p hs s x fail
  obtain ⟨q,t⟩ := common_prime hw
  exact exclude q t.prime (t.dvd_minor (fun h => h hx) minor)
    (t.allowedSeven (fun h => h hx) small pair)

/-- All deletions are tested at the same prime and with the same support. -/
def TripleTest (V : Set I) (l : ℕ) : Prop :=
  ∀ n x, x ∉ V → (univ.filter (· ∈ piece C (n+1) x)).card ≤ 3 →
    (∃ m : ℤ, m ≠ 0 ∧ Minor x m ∧ (l : ℤ) ∣ m) ∧
    (∀ y z, Triple (n+1) x y z →
      (y ∈ V ∧ ∀ m, ColumnDivisor n x y z m → (l : ℤ) ∣ m) ∨
      (z ∈ V ∧ ∀ m, ColumnDivisor n x z y m → (l : ℤ) ∣ m)) ∧
    (∀ a b : I, CubicPair a b → AllowedSeven l) ∧
    ∀ (L : Type) [Field L] [Finite L] [CharP L l] (ψ : I → L), ResidueCharacter V ψ →
      ∀ a : I, ψ a ^ (l ^ (if l = 2 then 2 else 2^(n+2))) = ψ a

include hs in
theorem Test.triples (t : Test V l) {i : I}
    (motion : DyadicMotion (IntrinsicSphericalization.simpleDimension C i ^ 2)) :
    TripleTest V l := by
  intro n x out small
  obtain ⟨m,nz,cert⟩ := nonzero_minor p hs motion small
  exact ⟨⟨m,nz,cert,t.dvd_minor out cert⟩,fun _ _ h => t.triple_choice out h,
    fun _ _ pair => t.allowedSeven out small pair,
    fun _ _ _ _ _ c => t.triple_period c out small⟩

end PrimeOrbit
end CatLib.Frobenius.Tower
