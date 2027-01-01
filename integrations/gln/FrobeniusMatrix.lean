/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:20:10 +08:00
-/
import integrations.gln.CocycleInverses

/-! # A split Frobenius matrix before specialization

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), LFunctions/GroupRingDeterminant/
TopTermFormula.lean. A geometric element acting without fixed vectors
splits off the denominator before the change of coefficients.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory UniversalCocycleFamily
open FoxDerivatives ConstantField₂ TwistedGroupRingMap GaussianElimination TruncatedEulerProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
  {O : Type} [CommRing O] [Algebra O (PadicAlgClosure₃ l)]
  [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgClosure₃ l)]


def EulerMatrix (l p : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [Algebra O (PadicAlgClosure₃ l)]
    {H : Subgroup (GK K)} (Z : ValuationSubringSet K)
    {Λ : Type} [Ring Λ] [Algebra O Λ] (π : H → Λ) (r : ℕ) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) Λ) : Prop :=
  ∀ b (τ : Λ →ₐ[O] Matrix (Fin b) (Fin b) (PadicAlgClosure₃ l)) (κ : GK K → (PadicAlgClosure₃ l)[X]),
    (∀ g : H, κ g.1⁻¹ = (τ (π g)).charpolyRev) →
    IsLFunctionQuotient p H Z κ
      (expand _ r (bm τ.toRingHom ((p^r : ℕ) • A)).charpolyRev) 1

theorem frobenius_matrix (hB : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H)
    (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H)
    {Λ : Type} [Ring Λ] [Algebra O Λ] (π : H →* Λ)
    (πo : IsOpen (π.ker : Set H)) (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1)
    (z : De) (hz : IsUnit (1 - π z.1))
    {d : Type} [Fintype d] [DecidableEq d]
    (ρ : Λ →ₐ[O] Matrix d d (PadicAlgClosure₃ l)) (hi : Function.Injective ρ) :
    ∃ r, 1 ≤ r ∧ Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧
      ∃ (m : ℕ) (A B : Matrix (Fin m) (Fin m) Λ), GroupInverse A B ∧ EulerMatrix l p O Z π r A := by
  have h1 := fundamentalIdentity_holds
  have hTM := cocycleTrace_of_invariantCharacters h1 compactMatrixGroup_lemma_holds
    (invariantCharacters_of_frobeniusOnTower frobeniusOnTower_holds)
  have lcπ : IsLocallyConstant π :=
    (FoxDerivatives.lc π.toHomUnits (by
      convert πo using 1
      ext g; exact Units.ext_iff)).comp Units.val
  obtain ⟨u,hu⟩ := hz.exists_left_inv
  obtain ⟨J,_,ξ',y',fam⟩ := open_family (O := O) hB H Z hH hZ hV De hD π πo πI
  let m := Fintype.card J
  let E := (Fintype.equivFin J).symm
  let ξ := ξ' ∘ E
  let y := y' ∘ E
  let μ := π.comp De.subtype
  have hξ : UniversalCocycleFamily.Fam l O μ {g : De | g.1.1 ∈ InertiaOff₂ Z} ξ y := by
    intro a _ _ τ
    exact ⟨fun i => (fam a τ).1 (E i),fun v hv g =>
      ((fam a τ).2 v hv g).trans (Fintype.sum_equiv E.symm _ _ (fun j => by simp [ξ,y]))⟩
  obtain ⟨r, hr, c1, c2, F', hF, c3⟩ := cst hB H hH
  obtain ⟨F, rfl⟩ : ∃ F : H, F.1 = F' := ⟨⟨_, hF⟩, rfl⟩
  obtain ⟨e1, e2⟩ := h1 l p ka K hB H hH
  have hn : De.Normal := ⟨fun g hg h => (hD _).2 ⟨Subtype.prop _, fun x ⟨n, hn, hx⟩ => by
    have := ((hD g).1 hg).2 (h.1.symm x) ⟨n, hn, by rw [← map_pow, hx]⟩
    show h.1 (g.1 (h.1.symm x)) = x
    rw [this, AlgEquiv.apply_symm_apply]⟩⟩
  let cj : H → De →* De := fun h => (MulAut.conjNormal h : MulAut De).toMonoidHom
  have cc : ∀ h, Continuous (cj h) := fun h => Continuous.subtype_mk (f := fun g : De => h * g.1 * h⁻¹) (by fun_prop) _
  obtain ⟨hp, hlp, _, _, -⟩ := id hB
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  obtain ⟨x, hx⟩ : ∃ x : PlaceOrbitQuotient H → H, ∀ o : PlaceOrbitQuotient H, o.out ≠ ⊤ → (x o).1 = fr p H o.out :=
    ⟨fun o => if h : o.out ≠ ⊤ then ⟨_, (e2 _ h).1⟩ else 1, fun o h => by simp only [dite_eq_left h]⟩
  have d1 : ∀ o : PlaceOrbitQuotient H, o.out ≠ ⊤ → 1 ≤ dg p H o.out := fun o ho => (e2 _ ho).2.1.1
  let A := reducedOperator μ ξ y z u (cj F⁻¹) (π F)
  have hf : ∀ n, {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out = n}.Finite :=
    fun n => (e1 n).subset fun o ho => ⟨ho.1.1,ho.2⟩
  let B := reducedOperator μ ξ y z u (cj F) (π F⁻¹)
  refine ⟨r,hr,c1,m,A,B,?_,?_⟩
  · exact reduced_inverse hξ (lcπ.comp_continuous continuous_subtype_val)
      (fun g hg => πI _ hg) z u hu (cj F⁻¹) (cj F) (cc _) (cc _)
      (fun g hg => conj_mem_inertiaOff₂ _ _ hg _) (fun g hg => conj_mem_inertiaOff₂ _ _ hg _)
      (fun g => by simp [cj]) (fun g => by simp [cj]) (π F) (π F⁻¹)
      (fun g => by simp [cj,μ,← map_mul,mul_assoc]) (fun g => by simp [cj,μ,← map_mul,mul_assoc])
      (by rw [← map_mul,mul_inv_cancel,map_one]) (by rw [← map_mul,inv_mul_cancel,map_one]) ρ hi
  intro b τ κ hκ
  refine ⟨by simp,fun N => ?_⟩
  rw [finprod_congr fun o : PlaceOrbitQuotient H => finprod_congr fun ho : IsPlaceOff Z (Quot.out o) ∧ _ => by rw [← hx o ho.1.1,hκ]]
  have zero : expand (PadicAlgClosure₃ l) r (τ.toRingHom 0).charpolyRev = 1 := by simp [Matrix.charpolyRev]
  rw [← zero]
  let σ : H →* Matrix _ _ (PadicAlgClosure₃ l) := τ.toMonoidHom.comp π
  obtain ⟨f,f1,f2⟩ := rc H hH Z σ (lcπ.comp τ) fun g hg => by
    have t : σ g = 1 := (congrArg τ (πI g hg)).trans (map_one τ)
    rw [← mul_one (σ g⁻¹),← t,← map_mul,inv_mul_cancel,map_one,t]
  have f3 : ∀ g : H, du f g = σ g := fun g => by
    rw [du,← Subgroup.coe_inv,f2,inv_inv,transpose_transpose]
  refine LogarithmicDerivative.main _ _ (fun o => σ (x o)) (fin_lt _ _ hf) (fun o ho => d1 o ho.1) r hr
    (fun o ho => c2 _ (e2 _ ho.1).1 _ fun c hc => AffineCurveCorrespondences.frobenius_apply_of_mem_kSet p (e2 _ ho.1).2.1 hc) _ _ (fun j hj => ?_) N
  have tm := hTM l p ka K hB H Z b f hH hZ hV f1
  obtain ⟨T',t1,t2⟩ := tm.2 (F ^ j : H) (F ^ j).2 (r * j) r (Nat.mul_pos hr hj) (c3 j) c1
  obtain ⟨e,he⟩ := zc H Z De hD f (fun g => τ (μ g)) (fun g => (f3 g.1).symm)
  have := tm.1
  have := Module.Finite.equiv e
  have it : ∀ (j : ℕ) (g : De), ((cj F⁻¹)^[j] g).1 = (F ^ j)⁻¹ * g * F ^ j := fun j g => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', pow_succ]; simp [cj, mul_assoc] at ih ⊢; simp [ih, mul_assoc]
  have t3 := reduced_trace hξ (lcπ.comp_continuous continuous_subtype_val)
    (fun g hg => πI _ hg) z u hu (cj F⁻¹) (cc _) (fun g hg => conj_mem_inertiaOff₂ _ _ hg _)
    (π F) (fun g => by simp [cj,μ,← map_mul,mul_assoc]) τ j hj (e.conj T') fun v g => by
    obtain ⟨v,rfl⟩ := e.surjective v
    rw [LinearEquiv.conj_apply_apply,e.symm_apply_apply,he,he,t1,f3,map_pow,it];rfl
  rw [LinearMap.trace_conj'] at t3
  have s2 : bm τ.toRingHom ((p^r : ℕ) • A) =
      ((p : PadicAlgClosure₃ l) ^ r) • bm τ.toRingHom A := by
    ext i j
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    simp only [bm,of_apply,Matrix.smul_apply,map_nsmul]
  rw [s2,_root_.smul_pow,trace_smul,smul_eq_mul,← pow_mul,t3,map_zero,zero_pow (by omega : j ≠ 0),
    trace_zero,zero_sub,← mul_neg,neg_sub]
  rw [f3,map_pow,sn] at t2
  change _ = _ * (_ * ((σ F ^ j).trace - _))
  rw [← mul_assoc,← t2]
  refine finsum_congr fun o => finsum_congr fun ho => ?_
  rw [← hx o ho.1.1,← Subgroup.coe_inv,← Subgroup.coe_pow,f2,trace_transpose,inv_pow,inv_inv,map_pow]

open Lean in
run_cmd do
  let axioms ← collectAxioms ``frobenius_matrix
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "frobenius_matrix depends on {ax}"
  logInfo m!"frobenius_matrix uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
