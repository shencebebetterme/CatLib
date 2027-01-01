/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:44:42 +08:00
-/
import integrations.gln.SchurReduction

/-! # The twisted local polynomial at finite depth -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open FunctionFieldLFunctionRoots Deformation Cv Cv.CentralCharacter₂ Cv.WhittakerUnfolding Polynomial
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {k K : Type} [Field k] [Field K] [Algebra k K] {ℓ n r : ℕ} [Fact ℓ.Prime]
  {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
  {F : AdditiveCharacterFrame k K (PadicAlgCl ℓ)}
  {w : Sat k K (PadicAlgCl ℓ)}

theorem Place.power_in_order (P : Place s) {x : PadicAlgCl ℓ} {m : ℕ} (hm : 0 < m)
    (h : x^m ∈ s.order) : x ∈ s.order := by
  obtain ⟨a,b⟩ := s.mem_order.mp h
  have hx := P.pow_mem hm a
  rw [(show s.relates x (s.val x) from ⟨hx,rfl⟩).pow m |>.2] at b
  refine s.mem_order.mpr ⟨hx,Deformation.series_integral ℓ (IsIntegral.of_pow hm ?_)⟩
  exact isIntegral_algebraMap (x := (⟨_,b⟩ : seriesOrder ℓ))

theorem Place.twist_in_order (P : Place s) (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (v : FunctionFieldLanglands.P k K) : twistAt F v ∈ s.order ∧ (twistAt F v)⁻¹ ∈ s.order := by
  obtain ⟨m,n,e⟩ := twist_order hF
  exact ⟨P.power_in_order n (by rw [e];exact s.order.one_mem),
    P.power_in_order n (by rw [inv_pow,e,inv_one];exact s.order.one_mem)⟩

theorem Place.laurent (P : Place s) (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (u : (Nat.card k : SeriesClosure ℓ) ≠ 0)
    (hw : ∀ v, (∀ x ∈ w v, x ∈ s.order) ∧ (w v).prod = 1) :
    LaurentData s.order F (w.mul (chS F.pi F.ch)) := by
  have := hF.1.1
  have a : F.sq ∈ s.order := P.power_in_order (m := 2) (by decide) (by
    rw [hF.2.2.2.2.2.2.2.1];exact natCast_mem _ _)
  have b := P.square_root hF u
  have z : F.sq ≠ 0 := fun e => b.2.2 (by rw [e];exact Specialization.zero.2)
  have i : F.sq⁻¹ ∈ s.order := by
    apply P.power_in_order (m := 2) (by decide)
    refine s.mem_order.mpr ⟨s.O.pow_mem b.2.1 2,?_⟩
    have : Fact ℓ.Prime := inferInstance
    have := CharP.of_ringHom_of_ne_zero (algebraMap (ZMod ℓ) (SeriesClosure ℓ)) ℓ
      (Fact.out : ℓ.Prime).ne_zero
    have eq := (Specialization.nat s (Nat.card k)).mul
      (show s.relates (F.sq⁻¹^2) (s.val (F.sq⁻¹^2)) from ⟨s.O.pow_mem b.2.1 2,rfl⟩)
    rw [← hF.2.2.2.2.2.2.2.1,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ z)] at eq
    have e : s.val (F.sq⁻¹^2) = (Nat.card k : SeriesClosure ℓ)⁻¹ :=
      by rw [inv_pow];exact eq_inv_of_mul_eq_one_right (eq.2.symm.trans Specialization.one.2)
    rw [e]
    apply Deformation.series_integral
    rw [← map_natCast (algebraMap (ZMod ℓ) (SeriesClosure ℓ)),← map_inv₀]
    exact IsIntegral.map_of_comp_eq
      ((algebraMap (Series ℓ) (seriesOrder ℓ)).comp PowerSeries.C)
      (RingHom.id (SeriesClosure ℓ)) (Subsingleton.elim _ _) (isIntegral_algebraMap)
  refine ⟨fun x => P.power_in_order (Nat.card_pos (α := k)) ?_,a,i,fun v hv => ?_⟩
  · rw [← AddChar.map_nsmul_eq_pow,card_nsmul_eq_zero',AddChar.map_zero_eq_one]
    exact s.order.one_mem
  have j := P.twist_in_order hF v
  rw [satake_mul_character_apply]
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
    exact s.order.mul_mem j.1 ((hw v).1 y hy)
  rw [Multiset.prod_map_mul (f := fun _ => _) (g := fun x => x)]
  simpa [twistAt,(hw v).2,← inv_pow] using s.order.pow_mem j.2 (w v).card

theorem Specialization.factors_twist (n : ℕ) (v : P k K) (i : twistAt F v ∈ s.order)
    (h : ∀ x ∈ w v, x ∈ s.order) :
    s.factors (n+1) (w.mul (chS F.pi F.ch) v) =
      (s.factors (n+1) (w v)).scaleRoots (s.atDepth (n+1) (twistAt F v)) := by
  have := cut_nontrivial ℓ n
  rw [satake_mul_character_apply]
  change s.factors (n+1) ((w v).map (fun x => twistAt F v * x)) = _
  generalize w v = A at *
  induction A using Multiset.induction_on with
  | empty => simp [factors]
  | @cons x A ih =>
    have hx := h x (Multiset.mem_cons_self _ _)
    have e := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    have f (z) (B) : s.factors (n+1) (z ::ₘ B) =
        (X - C (s.atDepth (n+1) z)) * s.factors (n+1) B := by
      simp [factors,atDepth]
    have mo : (s.factors (n+1) A).Monic :=
      (monic_multiset_prod_of_monic A _ (fun x _ => monic_X_sub_C (s.entry x))).map _
    rw [Multiset.map_cons,f,f,e,mul_scaleRoots',X_sub_C_scaleRoots,s.atDepth_mul _ i hx,mul_comm
      (s.atDepth (n+1) (twistAt F v))]
    rw [(monic_X_sub_C _).leadingCoeff,mo.leadingCoeff,one_mul]
    exact one_ne_zero

open Lean in
run_cmd do
  for name in [``Place.power_in_order, ``Place.twist_in_order, ``Place.laurent,
      ``Specialization.factors_twist] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
