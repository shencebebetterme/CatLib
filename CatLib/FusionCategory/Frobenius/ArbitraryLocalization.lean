/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:00:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.EtaleLocalization

/-! # Extending local isomorphisms from simple multiplicities

Both sides of the degree-one map are additive in the test object. The
same finite resolution of its identity through simples works after
localization, on both sides simultaneously.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoinvariants
open CategoryTheory MonoidalCategory MonObj Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    (X : C) {U V : C}

local notation "R" => InvariantAlgebra X
local notation "F" => fun Y => R ⊗[ℂ] (Y ⟶ X)
local notation "M" => ColumnModule X

def freePrecomp (f : U ⟶ V) : (F) V →ₗ[R] (F) U :=
  LinearMap.baseChange R (Linear.leftComp ℂ X f)

theorem degreeOne_naturality (f : U ⟶ V) (x : (F) V) :
    degreeOne X U (freePrecomp X f x) = precomp X f (degreeOne X V x) := by
  induction x using TensorProduct.inductionOn with
  | add x y h k => rw [map_add, map_add, h, k, map_add, map_add]
  | tmul r x =>
    rw [freePrecomp, LinearMap.baseChange_tmul, degreeOne_tmul, degreeOne_tmul, map_smul]
    change r • DirectSum.of (columns X U) 1 ((f ≫ x) ≫ _) =
      r • (precomp X f) (DirectSum.of (columns X V) 1 (x ≫ _))
    rw [precomp_of, Category.assoc]

section Split
variable {n : ℕ} (Y : Fin n → C) (p : ∀ i, U ⟶ Y i) (q : ∀ i, Y i ⟶ U)
    (hp : ∑ i, p i ≫ q i = 𝟙 U)
include hp

theorem freePrecomp_total (x : (F) U) :
    ∑ i, freePrecomp X (p i) (freePrecomp X (q i) x) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y h k => simp only [map_add, Finset.sum_add_distrib, h, k]
  | tmul r x =>
    simp only [freePrecomp, LinearMap.baseChange_tmul, Linear.leftComp_apply,
      ← TensorProduct.tmul_sum, ← Category.assoc, ← Preadditive.sum_comp, hp, Category.id_comp]

theorem precomp_total (x : M U) :
    ∑ i, precomp X (p i) (precomp X (q i) x) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y h k => simp only [map_add, Finset.sum_add_distrib, h, k]
  | of a x => simp only [precomp_of, ← Category.assoc, ← map_sum,
      ← Preadditive.sum_comp, hp, Category.id_comp]

end Split

private theorem localized_total {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (S : Submonoid A) {n : ℕ} (N : Fin n → Type*)
    [∀ i, AddCommGroup (N i)] [∀ i, Module A (N i)]
    (f : ∀ i, L →ₗ[A] N i) (g : ∀ i, N i →ₗ[A] L)
    (total : ∀ x : L, ∑ i, g i (f i x) = x) (x : LocalizedModule S L) :
    ∑ i, LocalizedModule.map S (g i) (LocalizedModule.map S (f i) x) = x := by
  have he : ∑ i, (g i).comp (f i) = LinearMap.id := by
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    exact total y
  have hc (i : Fin n) : LocalizedModule.map S (g i) (LocalizedModule.map S (f i) x) =
      LocalizedModule.map S ((g i).comp (f i)) x := by
    induction x with | _ y s
    simp only [LocalizedModule.map_mk, LinearMap.comp_apply]
  simp only [hc, ← LinearMap.sum_apply, ← map_sum, he, LocalizedModule.map_id, LinearMap.id_apply]

variable (S : Submonoid (InvariantAlgebra X))

theorem localized_degreeOne_naturality (f : U ⟶ V) (x : LocalizedModule S ((F) V)) :
    LocalizedModule.map S (degreeOne X U) (LocalizedModule.map S (freePrecomp X f) x) =
      LocalizedModule.map S (precomp X f) (LocalizedModule.map S (degreeOne X V) x) := by
  induction x with | _ y s
  simp only [LocalizedModule.map_mk, degreeOne_naturality]

/-- Local isomorphisms on simple test objects suffice for all test objects. -/
theorem localized_bijective_of_simples
    (hs : ∀ (Y : C) [Simple Y], Function.Bijective (LocalizedModule.map S (degreeOne X Y))) (U : C) :
    Function.Bijective (LocalizedModule.map S (degreeOne X U)) := by
  obtain ⟨n, v, ⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) U).exists_rep_decomposition
  let Y := fun i => (v i).rep
  let p := fun i => e.hom ≫ biproduct.π Y i
  let q := fun i => biproduct.ι Y i ≫ e.inv
  have hp : ∑ i, p i ≫ q i = 𝟙 U := by
    simp only [p, q, Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc, ← Preadditive.sum_comp]
    rw [biproduct.total, Category.comp_id, Iso.hom_inv_id]
  have hF := localized_total S (fun i => (F) (Y i)) (fun i => freePrecomp X (q i))
    (fun i => freePrecomp X (p i)) (freePrecomp_total X Y p q hp)
  have hM := localized_total S (fun i => M (Y i)) (fun i => precomp X (q i))
    (fun i => precomp X (p i)) (precomp_total X Y p q hp)
  constructor
  · intro x y h
    refine (hF x).symm.trans (Eq.trans ?_ (hF y))
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (LocalizedModule.map S (freePrecomp X (p i)))
    apply (hs (Y i)).injective
    rw [localized_degreeOne_naturality, localized_degreeOne_naturality, h]
  · intro y
    choose z hz using fun i => (hs (Y i)).surjective (LocalizedModule.map S (precomp X (q i)) y)
    refine ⟨∑ i, LocalizedModule.map S (freePrecomp X (p i)) (z i), ?_⟩
    rw [map_sum]
    simp only [localized_degreeOne_naturality, hz]
    exact hM y

/-- In the presence of the fiber comparison on every object, each
localized column module is free on the columns of degree one. -/
theorem localized_bijective_all_of_etale (m : Ideal R) [m.IsMaximal] {A : C} [MonObj A]
    (e : ∀ U : C, (U ⟶ A) ≃ₗ[ℂ] ColumnFiber X U m)
    (enat : ∀ {U V : C} (f : U ⟶ V) (x : V ⟶ A), e U (f ≫ x) = fiberMap X m f (e V x))
    (eunit : e (𝟙_ C) η[A] = toColumnFiber X (𝟙_ C) m 1)
    (emul : ∀ {U V : C} (x : U ⟶ A) (y : V ⟶ A),
      e (U ⊗ V) ((x ⊗ₘ y) ≫ μ[A]) = fiberProduct X m U V (e U x) (e V y))
    (he : IsConnectedEtaleAlgebraObject ℂ A)
    (h : ∀ Y : C, Function.Bijective (fiberGenerator X Y m)) (U : C) :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne X U)) :=
  localized_bijective_of_simples X m.primeCompl
    (fun Y _ => localized_bijective_of_etale X m e enat eunit emul he Y (h Y) (h _)) U

end CatLib.Frobenius.BraidCoinvariants
