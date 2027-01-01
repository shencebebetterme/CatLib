/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:40:35 +08:00
-/
import integrations.gln.SpecializedConverse

/-! # Mirabolic Fourier inversion after specialization

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/Whittaker/Part06.lean.
The descending induction only needs a nontrivial local character.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open Cv Cv.Approximation₂ Cv.CentralCharacter₂
variable {L : Type} [Field L] {F : AdditiveCharacterFrame k K L}
  {r : ℕ} {a : P k K → E}
variable {s : Specialization L E}
    {w : Sat k K L} {Wh : Fam k K (r+2) → L}
    {κ κ' : Fam k K (r+1) → L} {t t' : Fam k K (r+1)}
    {T : Finset (P k K)}

namespace Specialization

theorem val_zero (s : Specialization L E) : s.val 0 = 0 := zero.2
theorem val_one (s : Specialization L E) : s.val 1 = 1 := one.2

theorem value {z : L} (h : z ∈ s.O) : s.relates z (s.val z) := ⟨h,rfl⟩

def character {A : Type} [AddMonoid A] (s : Specialization L E) (ψ : AddChar A L)
    (h : ∀ x, ψ x ∈ s.O) : AddChar A E where
  toFun x := s.val (ψ x)
  map_zero_eq_one' := by rw [AddChar.map_zero_eq_one,val_one]
  map_add_eq_mul' x y := by rw [AddChar.map_add_eq_mul]; exact ((value (h x)).mul (value (h y))).2

theorem finsum {I : Type*} {f : I → L} (d : (Function.support f).Finite)
    (h : ∀ i, f i ∈ s.O) : s.relates (∑ᶠ i, f i) (∑ᶠ i, s.val (f i)) := by
  rw [finsum_eq_sum_of_support_subset _ (s := d.toFinset) (fun _ e => d.mem_toFinset.mpr e),
    finsum_eq_sum_of_support_subset _ (show Function.support (fun i => s.val (f i)) ⊆ d.toFinset by
      intro i e
      apply d.mem_toFinset.mpr
      exact fun z => e ((congrArg s.val z).trans s.val_zero))]
  exact sum _ fun i _ => value (h i)

end Specialization

theorem whittaker_zero {ψ : AddChar k E} {om : (P k K → K) →ₗ[k] k}
    {W : Fam k K (r+1) → E} (hw : IsWhittakerFunction₂ om ψ 0 W)
    (hc : ∀ γ, IsAdelicFamily (cst γ : Fam k K (r+1))) {V : P k K} {y : K}
    (hy : ψ (om (Pi.single V y)) ≠ 1) (g) (hg : IsAdelicFamily g) : W g = 0 := by
  have e : RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (r+1) 0 K) W g = 0 := by
    have a := Nat.decreasingInduction (motive := fun j _ => ∀ g, IsAdelicFamily g →
      RestrictedWhittakerSum (· ∈ PartialUnipotentSubgroup (r+1) j K) W g = 0)
      (fun j hj ih => restrictedWhittakerSum_descend_eq_zero hw hc hy ⟨j,hj⟩ ih)
      (fun g hg => ?_) (Nat.zero_le r)
    · exact a g hg
    change _ = (0 : Fam k K (r+1) → E) g
    rw [(hw.2.2 g hg).2]
    refine finsum_congr fun c => ?_
    rw [finsum_eq_if]
    exact if_congr (isMirabolicMatrix_iff_mem_partialUnipotentSubgroup _).symm rfl rfl
  unfold RestrictedWhittakerSum at e
  rw [← unipotent_eq_partialUnipotentSubgroup_zero] at e
  obtain ⟨ν,hν⟩ := QuotientGroup.mk_out_eq_mul (UpperUnitriangularSubgroup₂ (r+1) K) 1
  rw [finsum_eq_single _ (QuotientGroup.mk 1),hν,one_mul,ite_eq_left ν.2,
    hw.1 _ g ⟨hc _,fun _ a b =>
      (unipotent_eq_partialUnipotentSubgroup_zero.le (inv_mem ν.2)) a b (Nat.zero_le _)⟩ hg] at e
  · exact (mul_eq_zero.mp e).resolve_left (ψ.val_isUnit _).ne_zero
  intro c nc
  refine ite_eq_right fun h => nc ?_
  rw [← QuotientGroup.out_eq' c,QuotientGroup.eq]
  simpa using h

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Specialization.finsum, ``Modular.whittaker_zero] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
