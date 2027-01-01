/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:21:42 +08:00
-/
import integrations.gln.EulerPolynomial

/-! # Contragredient Frobenius over the original coefficient algebra -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G FunctionFieldLanglands
open HE HR ProductFormulaTraceTheory GaussianElimination MulOpposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {K : Type} [Field K] {H : Subgroup (GK K)} {Λ O : Type} [CommRing O]
    [Ring Λ] [Algebra O Λ] {R : Type} [CommRing R] [Algebra O R]
    {d : Type} [Fintype d] [DecidableEq d] {m l p r : ℕ} [Fact l.Prime]

def oppositeAction (π : H →* Λ) : H →* Λᵐᵒᵖ where
  toFun g := op (π g⁻¹)
  map_one' := by simp
  map_mul' g h := by simp

def oppositeSpecialization (ρ : Λ →ₐ[O] Matrix d d R) : Λᵐᵒᵖ →ₐ[O] Matrix d d R :=
  (transposeAlgEquiv (R := O) (m := d) (α := R)).symm.toAlgHom.comp (AlgHom.op ρ)

theorem opposite_injective {ρ : Λ →ₐ[O] Matrix d d R} (hi : Function.Injective ρ) :
    Function.Injective (oppositeSpecialization ρ) := by
  intro a b h
  change (ρ (unop a))ᵀ = (ρ (unop b))ᵀ at h
  exact unop_injective (hi (transpose_injective h))

def unopTranspose (A : Matrix (Fin m) (Fin m) Λᵐᵒᵖ) : Matrix (Fin m) (Fin m) Λ :=
  Aᵀ.map unop

theorem GroupInverse.unop {A B : Matrix (Fin m) (Fin m) Λᵐᵒᵖ} (h : GroupInverse A B) :
    GroupInverse (unopTranspose A) (unopTranspose B) := by
  have e (M N : Matrix (Fin m) (Fin m) Λᵐᵒᵖ) :
      unopTranspose M * unopTranspose N = unopTranspose (N * M) := by
    ext i j
    simp [unopTranspose,mul_apply]
  constructor
  · rw [e,e,h.commute]
  · rw [e,e,← mul_assoc,h.left]
  · rw [e,e,← mul_assoc,h.right]

theorem transpose_factor (A : Matrix d d R) : Aᵀ.charpolyRev = A.charpolyRev := by
  rw [charpolyRev,charpolyRev,← det_transpose (1 - _ • A.map C)]
  simp [Matrix.transpose_map]

theorem EulerMatrix.dual [Algebra O (PadicAlgClosure₃ l)] {π : H →* Λ}
    {Z : ValuationSubringSet K} {A : Matrix (Fin m) (Fin m) Λᵐᵒᵖ}
    (e : EulerMatrix l p O Z (oppositeAction π) r A) :
    EulerMatrix l p O Z (fun g : H => π g⁻¹) r (unopTranspose A) := by
  intro b τ κ eq
  have t := e b (oppositeSpecialization τ) κ (fun g => by
    rw [eq]
    exact (transpose_factor (τ (π g⁻¹))).symm)
  have a : bm (oppositeSpecialization τ).toRingHom ((p^r : ℕ) • A) =
      (bm τ.toRingHom ((p^r : ℕ) • unopTranspose A))ᵀ := by
    ext i j
    simp only [bm,of_apply,Matrix.smul_apply,map_nsmul,transpose_apply,unopTranspose,
      Matrix.map_apply]
    rfl
  rw [a,transpose_factor] at t
  exact t

open PadicSections.G.PurityGeneralLinear
variable {ka : Type} [Field ka] [Algebra ka K]
    [Algebra O (PadicAlgClosure₃ l)] [Algebra ℤ_[l] O] [IsScalarTower ℤ_[l] O (PadicAlgClosure₃ l)]

theorem dual_matrices (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H)
    (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H)
    (π : H →* Λ) (πo : IsOpen (π.ker : Set H))
    (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1)
    (z : De) (hz : IsUnit (1 - π z.1))
    (ρ : Λ →ₐ[O] Matrix d d (PadicAlgClosure₃ l)) (hi : Function.Injective ρ) :
    ∃ r, 1 ≤ r ∧ ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin m) Λ)
      (U V : Matrix (Fin n) (Fin n) Λ), EulerMatrix l p O Z π r A ∧
      EulerMatrix l p O Z (fun g : H => π g⁻¹) r U ∧ GroupInverse U V := by
  obtain ⟨r,hr,e,m,A,_,_,a⟩ := frobenius_matrix h H Z hH hZ hV De hD π πo πI z hz ρ hi
  have ko : IsOpen ((oppositeAction π).ker : Set H) := by
    apply Subgroup.isOpen_mono (H₁ := π.ker) _ πo
    intro x hx
    have he : π x⁻¹ = 1 := π.ker.inv_mem hx
    simp [MonoidHom.mem_ker,oppositeAction,he]
  have ki (g : H) (hg : g.1 ∈ InertiaOff₂ Z) : oppositeAction π g = 1 := by
    have he : π g⁻¹ = 1 := π.ker.inv_mem (show g ∈ π.ker from πI g hg)
    simp [oppositeAction,he]
  have hu : IsUnit (1 - oppositeAction π (z⁻¹).1) := by
    simpa [oppositeAction] using hz.op
  obtain ⟨s,_,e',n,U,V,t,u⟩ := frobenius_matrix h H Z hH hZ hV De hD
    (oppositeAction π) ko ki z⁻¹ hu (oppositeSpecialization ρ) (opposite_injective hi)
  have eq := Nat.pow_right_injective h.1.two_le (e.symm.trans e')
  subst s
  exact ⟨r,hr,m,n,A,unopTranspose U,unopTranspose V,a,u.dual,t.unop⟩

open Lean in
run_cmd do
  for name in [``opposite_injective,``GroupInverse.unop,``transpose_factor,``EulerMatrix.dual,
      ``dual_matrices] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
