/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:13:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Multidegree
public import CatLib.FusionCategory.Frobenius.BraidPadding
public import CatLib.CategoryTheory.Abelian.SimpleComponents

/-! # From simple colors to the spectrum on every repeated object

A power with trivial endpoint permutation respects every word summand
of a biproduct. Some such summand detects the given eigenvector, even
when the decomposition has repeated simple factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ColoredBraid
open CategoryTheory MonoidalCategory Limits ArtinBraid
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I : Type*} {C : Type*} [Category* C] [FusionCategory ℂ C]
    [BraidedCategory C] {n : ℕ}

theorem retract_spectrum {X Y S : C} (e : Retract X Y) (b : GroupOn n) {x : ℂ}
    (hx : (braidMultiplicityAction ℂ X S n b).HasEigenvalue x) :
    (braidMultiplicityAction ℂ Y S n b).HasEigenvalue x := by
  obtain ⟨u,hu,hn⟩ := hx.exists_hasEigenvector
  have he : u ≫ BraidPadding.move X b = x • u := Module.End.mem_eigenspace_iff.mp hu
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := u ≫ BraidPadding.powerMap e.i n)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · change (_ ≫ BraidPadding.powerMap e.i n) ≫ BraidPadding.move Y b = _
    rw [Category.assoc,← BraidPadding.move_powerMap,← Category.assoc,he,Linear.smul_comp]
  · intro hz
    apply hn
    simpa only [Category.assoc,BraidPadding.powerMap_retract e,Category.comp_id,zero_comp] using
      congrArg (· ≫ BraidPadding.powerMap e.r n) hz

variable (A : I → C) [HasBiproduct A]

theorem proj_intertwine (w : Fin n → I) (b : stabilizer w) :
    proj A w ≫ coloredMove A w b = move A b.val ≫ proj A w := by
  have hw : w ∘ endpointPerm n b.val = w := b.property
  have hh := move_selector A b.val w
  rw [hw] at hh
  rw [coloredMove,← Category.assoc,← selector,← Category.assoc,← hh,Category.assoc,
    selector,Category.assoc,incl_proj,Category.comp_id]

omit [BraidedCategory C] in
theorem exists_projection [Fintype I] {S : C} {u : S ⟶ ambient A n} (hn : u ≠ 0) :
    ∃ w : Fin n → I, u ≫ proj A w ≠ 0 := by
  by_contra! h
  apply hn
  have e := congrArg (fun a => u ≫ a) (sum_selector A n)
  simpa only [Preadditive.comp_sum,selector,← Category.assoc,h,zero_comp,Finset.sum_const_zero,
    Category.comp_id] using e.symm

theorem eigenvalue_of_projection {S : C} {u : S ⟶ ambient A n}
    (b : GroupOn n) (hp : endpointPerm n b = 1) {x : ℂ} (he : u ≫ move A b = x • u)
    (w : Fin n → I) (hne : u ≫ proj A w ≠ 0) :
    ∃ c : stabilizer w, c.val = b ∧ (multiplicityAction w ℂ A S c).HasEigenvalue x := by
  let c : stabilizer w := ⟨b,show w ∘ endpointPerm n b = w by rw [hp]; rfl⟩
  refine ⟨c,rfl,Module.End.hasEigenvalue_of_hasEigenvector (x := u ≫ proj A w)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_,hne⟩⟩
  change (u ≫ proj A w) ≫ coloredMove A w c = _
  rw [Category.assoc,proj_intertwine,← Category.assoc]
  exact (congrArg (· ≫ proj A w) he).trans (by rw [Linear.smul_comp])

theorem pure_detects [Fintype I] (S : C) (b : GroupOn n) (hp : endpointPerm n b = 1)
    {x : ℂ} (hx : (braidMultiplicityAction ℂ (⨁ A) S n b).HasEigenvalue x) :
    ∃ (w : Fin n → I) (c : stabilizer w), c.val = b ∧
      (multiplicityAction w ℂ A S c).HasEigenvalue x := by
  obtain ⟨u,hu,hn⟩ := hx.exists_hasEigenvector
  have he : u ≫ move A b = x • u := Module.End.mem_eigenspace_iff.mp hu
  obtain ⟨w,hne⟩ := exists_projection A hn
  exact ⟨w,eigenvalue_of_projection A b hp he w hne⟩

theorem detects_power [Fintype I] (S : C) (b : GroupOn n) {x : ℂ}
    (hx : (braidMultiplicityAction ℂ (⨁ A) S n b).HasEigenvalue x) :
    ∃ (m : ℕ) (_ : 0 < m) (w : Fin n → I) (c : stabilizer w),
      c.val = b^m ∧ (multiplicityAction w ℂ A S c).HasEigenvalue (x^m) := by
  obtain ⟨m,hm,he⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (endpointPerm n b))
  exact ⟨m,hm,pure_detects A S (b^m) (by rw [map_pow,he]) (by rw [map_pow]; exact hx.pow m)⟩

attribute [local instance] Abelian.hasFiniteBiproducts

variable (C) in
def SimpleSpectrum : Prop :=
  ∀ (m : ℕ) (F : Fin m → C), (∀ i, Simple (F i)) →
    ∀ (n : ℕ) (w : Fin n → Fin m) (S : C) [Simple S] (b : stabilizer w) (x : ℂ),
      (multiplicityAction w ℂ F S b).HasEigenvalue x →
      ∃ h : IsIntegral ℤ x, IsUnit (⟨x,h⟩ : integralClosure ℤ ℂ)

theorem simple_iff : SimpleSpectrum C ↔ MonochromaticBraidSpectrum ℂ C := by
  constructor
  · intro h X S _ n b x hx
    obtain ⟨m,v,⟨e⟩⟩ := FusionCenter.exists_rep_decomposition ℂ X
    obtain ⟨k,hk,w,c,_,hc⟩ := detects_power (fun i => (v i).rep) S b
      (retract_spectrum ⟨e.hom,e.inv,e.hom_inv_id⟩ b hx)
    exact IsIntegral.of_pow hk (h m (fun i => (v i).rep) (fun _ => inferInstance) n w S c _ hc).choose
  · intro h m F _ n w S _ b x hx
    exact ⟨_,eigenvalue_isUnit w ℂ F S h b hx⟩

end CatLib.Frobenius.ColoredBraid
