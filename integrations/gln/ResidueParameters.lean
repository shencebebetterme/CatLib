/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:51:44 +08:00
-/
import integrations.gln.SpecializedTwist

/-! # Normalized lifts of Satake parameters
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

/-- Only the data away from the conductor and the auxiliary place enter. -/
def Lifts (s : Specialization L E) (F : AdditiveCharacterFrame k K L)
    (n : ℕ) (w : Sat k K L) (a : P k K → E) : Prop :=
  (∀ v ∉ F.S, (w v).card = n ∧ (w v).prod = 1) ∧
  ∀ v ∉ F.T, (∀ x ∈ w v, x ∈ s.O) ∧ ((w v).map s.val).sum = a v

theorem Lifts.det (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (h : Lifts s F n w a) : HasRankAndHeckeDeterminant F n (w.mul (chS F.pi F.ch)) := by
  apply WOk_mul_chS₂ hF
  refine ⟨0,1,⟨by simp,fun _ _ => rfl,fun _ _ _ => rfl⟩,fun v hv => ⟨(h.1 v hv).1,?_⟩⟩
  simp [chS,(h.1 v hv).2]

theorem Specialization.nat (s : Specialization L E) (d : ℕ) : s.relates d d := by
  induction d with
  | zero => simpa using (zero (s := s))
  | succ d ih => simpa using ih.add one

theorem Place.square_root (P : Place s) (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (u : (Nat.card k : E) ≠ 0) :
    F.sq ∈ s.O ∧ F.sq⁻¹ ∈ s.O ∧ s.val F.sq ≠ 0 := by
  have t : s.relates (F.sq^2) (Nat.card k) := by
    rw [hF.2.2.2.2.2.2.2.1]
    exact s.nat _
  have i := P.pow_mem (by decide) t.1
  have e := (show s.relates F.sq (s.val F.sq) from ⟨i,rfl⟩).pow 2
  have nz : s.val F.sq ≠ 0 := fun z => u (by rw [← t.2,e.2,z];simp)
  exact ⟨i,P.units _ i nz,nz⟩

theorem Lifts.integral (hF : F.IsAdmissibleAdditiveCharacterFrame) (P : Place s)
    (u : (Nat.card k : E) ≠ 0) (h : Lifts s F n w a) : LaurentData s.O F (w.mul (chS F.pi F.ch)) := by
  have := hF.1.1
  have b := P.square_root hF u
  refine ⟨fun x => P.pow_mem (Nat.card_pos (α := k)) ?_,b.1,b.2.1,fun v hv => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero',AddChar.map_zero_eq_one]
    exact s.O.one_mem
  have i := twist_integral hF P v
  have vs : v ∉ F.S := fun t => hv (Finset.mem_insert_of_mem t)
  rw [satake_mul_character_apply]
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact s.O.mul_mem i.1 ((h.2 v hv).1 y hy)
  rw [Multiset.prod_map_mul (f := fun _ => _) (g := fun x => x)]
  simpa [twistAt,(h.1 v vs).2,← inv_pow] using s.O.pow_mem i.2.1 (w v).card

theorem Lifts.realizes (hF : F.IsAdmissibleAdditiveCharacterFrame) (P : Place s)
    (hl : Nonempty (L ≃+* ℂ)) (u : (Nat.card k : E) ≠ 0) (h : Lifts s F (r+2) w a)
    (c : LocalComparison s F (w.mul (chS F.pi F.ch)) r) :
    Realizes (r+2) (fun v => s.val F.sq ^ ((r+1)*v.deg) * (s.val (twistAt F v) * a v)) F.T := by
  refine c.form hF hl (h.det hF) u (h.integral hF P u) (fun v hv => ?_)
  rw [eigenvalue,twisted_linear,mul_one,← (h.2 v hv).2]
  have b : s.relates F.sq (s.val F.sq) := ⟨(P.square_root hF u).1,rfl⟩
  have d : s.relates (twistAt F v) (s.val (twistAt F v)) := ⟨(twist_integral hF P v).1,rfl⟩
  exact (b.pow _).mul (d.mul (Specialization.multiset_sum (h.2 v hv).1))

end Modular

open Lean in
run_cmd do
  for name in [``Modular.Lifts.det, ``Modular.Place.square_root, ``Modular.Lifts.integral,
      ``Modular.Lifts.realizes] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
