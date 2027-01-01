/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:57:48 +08:00
-/
import integrations.gln.FrobeniusMatrix

/-! # Polynomiality over finite coefficient rings by a split trace formula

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

omit [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgClosure₃ l)] in
theorem EulerMatrix.specialize (hB : IsFunctionFieldCharPrimeToEll l p ka K)
    (hi : Function.Injective (algebraMap O (PadicAlgClosure₃ l)))
    {H : Subgroup (GK K)} {Z : ValuationSubringSet K} (hH : IsOpenGaloisSubgroup₂ H)
    {G : Type} [Group G] [Finite G] {π : H → MonoidAlgebra O G}
    {r m : ℕ} (hr : 1 ≤ r) {A : Matrix (Fin m) (Fin m) (MonoidAlgebra O G)}
    (h : EulerMatrix l p O Z π r A)
    {R : Type} [CommRing R] [Algebra O R] {d : ℕ}
    (ρ : MonoidAlgebra O G →ₐ[O] Matrix (Fin d) (Fin d) R) (κ : GK K → R[X])
    (hκ : ∀ g : H, κ g.1⁻¹ = (ρ (π g)).charpolyRev) :
    IsLFunctionQuotient p H Z κ (expand _ r (bm ρ.toRingHom ((p^r : ℕ) • A)).charpolyRev) 1 := by
  have h1 := fundamentalIdentity_holds
  have hS := DworkTheory.groupRingSeriesDetEqOne_holds
  obtain ⟨e1, e2⟩ := h1 l p ka K hB H hH
  obtain ⟨x, hx⟩ : ∃ x : PlaceOrbitQuotient H → H, ∀ o : PlaceOrbitQuotient H, o.out ≠ ⊤ → (x o).1 = fr p H o.out :=
    ⟨fun o => if h : o.out ≠ ⊤ then ⟨_, (e2 _ h).1⟩ else 1, fun o h => by simp only [dite_eq_left h]⟩
  have d1 : ∀ o : PlaceOrbitQuotient H, o.out ≠ ⊤ → 1 ≤ dg p H o.out := fun o ho => (e2 _ ho).2.1.1
  have hf : ∀ n, {o : PlaceOrbitQuotient H | IsPlaceOff Z o.out ∧ dg p H o.out = n}.Finite :=
    fun n => (e1 n).subset fun o ho => ⟨ho.1.1,ho.2⟩
  obtain ⟨D,w,w0,hw⟩ := exU _ _ (fun o => π (x o)) hf (fun o ho => d1 o ho.1) m r hr
    ((p^r : ℕ) • A) 0
  refine ⟨by simp,fun N => ?_⟩
  rw [finprod_congr fun o : PlaceOrbitQuotient H => finprod_congr fun ho : IsPlaceOff Z (Quot.out o) ∧ _ => by rw [← hx o ho.1.1,hκ]]
  have zero : expand R r (ρ.toRingHom 0).charpolyRev = 1 := by simp [Matrix.charpolyRev]
  rw [← zero]
  refine (hw R _ ρ.toRingHom).1 ?_ N
  refine LeadingCoefficient.det_powerSeries_block_matrix_eq_one hS (PadicAlgClosure₃ l)
    hi D (fun n => w.map (PowerSeries.coeff n)) w0 (fun b τ => (hw _ _ τ.toRingHom).2 ?_) R _ ρ
  let k := fun g : GK K => if a : g⁻¹ ∈ H then (τ (π ⟨g⁻¹,a⟩)).charpolyRev else 1
  have eq (g : H) : k g.1⁻¹ = (τ (π g)).charpolyRev := by simp [k,g.2]
  intro N
  have q := (h b τ k eq).2 N
  rw [finprod_congr fun o : PlaceOrbitQuotient H => finprod_congr fun ho : IsPlaceOff Z (Quot.out o) ∧ _ => by rw [← hx o ho.1.1,eq]] at q
  rw [map_zero,show expand (PadicAlgClosure₃ l) r
    (0 : Matrix (Fin b) (Fin b) (PadicAlgClosure₃ l)).charpolyRev = 1 by simp [Matrix.charpolyRev]]
  exact q

theorem euler_polynomial (hB : IsFunctionFieldCharPrimeToEll l p ka K)
    (hi : Function.Injective (algebraMap O (PadicAlgClosure₃ l)))
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H)
    (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H)
    {G : Type} [Group G] [Finite G] (π : H →* MonoidAlgebra O G)
    (πo : IsOpen (π.ker : Set H)) (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1)
    (z : De) (hz : IsUnit (1 - π z.1))
    {R : Type} [CommRing R] [Algebra O R] {d : ℕ}
    (ρ : MonoidAlgebra O G →ₐ[O] Matrix (Fin d) (Fin d) R) (κ : GK K → R[X])
    (hκ : ∀ g : H, κ g.1⁻¹ = (ρ (π g)).charpolyRev) :
    ∃ P, IsLFunctionQuotient p H Z κ P 1 := by
  let _ : Fintype G := Fintype.ofFinite _
  obtain ⟨r,hr,_,m,A,_,_,e⟩ := frobenius_matrix (O := O) hB H Z hH hZ hV De hD π πo πI z hz
    ((Algebra.ofId O (PadicAlgClosure₃ l)).mapMatrix.comp (Algebra.leftMulMatrix (MonoidAlgebra.basis G O)))
    ((Matrix.map_injective hi).comp (Algebra.leftMulMatrix_injective _))
  exact ⟨_,e.specialize hB hi hH hr ρ κ hκ⟩

open Lean in
run_cmd do
  for name in [``EulerMatrix.specialize,``euler_polynomial] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
