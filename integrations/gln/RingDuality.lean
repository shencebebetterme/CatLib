/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:24:55 +08:00
-/
import integrations.gln.MatrixRoots

/-! # Polynomial functional equation over a local coefficient ring

The two integral operators at each excluded orbit are chosen before
the specialization of the finite group algebra. In particular the
correction factors use no bases of inertia invariants after reduction.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G FunctionFieldLanglands
open HE HR ProductFormulaTraceTheory GaussianElimination TwistedGroupRingMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {G : Type} [Group G] [Finite G]
local notation "𝓞ₗ" => PadicAlgClosureIntegers₅ l
local notation "L" => MonoidAlgebra (PadicAlgClosureIntegers₅ l) G

theorem ring_duality (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (H : Subgroup (GK K)) (Z : ValuationSubringSet K) (hH : IsOpenGaloisSubgroup₂ H)
    (hZ : Z.Finite) (hV : ∃ V ∈ Z, V ≠ ⊤)
    (De : Subgroup H) (hD : ∀ g, g ∈ De ↔ g.1 ∈ barPart p H)
    (π : H →* L) (πo : IsOpen (π.ker : Set H))
    (πI : ∀ g : H, g.1 ∈ InertiaOff₂ Z → π g = 1)
    (z : De) (hz : IsUnit (1 - π z.1)) :
    ∃ (S : Finset (PlaceOrbitQuotient H)) (B C' : PlaceOrbitQuotient H → L),
      (∀ o, o ∈ S ↔ o.out ≠ ⊤ ∧ below o.out ∈ Z) ∧
      (∀ o ∈ S, LocalPair l p o.out π (B o) (C' o)) ∧
      ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra 𝓞ₗ R] (d : ℕ)
        (ρ : L →ₐ[𝓞ₗ] Matrix (Fin d) (Fin d) R) (κ κv : GK K → R[X]),
        (∀ g : H, κ g.1⁻¹ = (ρ (π g)).charpolyRev) →
        (∀ g : H, κv g.1⁻¹ = (ρ (π g⁻¹)).charpolyRev) →
        ∃ P Q, IsLFunctionQuotient p H Z κ P 1 ∧ IsLFunctionQuotient p H Z κv Q 1 ∧
          IsUnit Q.leadingCoeff ∧
          C Q.leadingCoeff * P * localProduct p S ρ.toRingHom C' =
            dilate (p : R) Q.reverse * localProduct p S ρ.toRingHom B := by
  have hi : Function.Injective (algebraMap 𝓞ₗ (PadicAlgClosure₃ l)) := Subtype.val_injective
  let _ : Fintype G := Fintype.ofFinite _
  obtain ⟨r,hr,m,n,A,U,V,a,u,uv⟩ := dual_matrices (O := 𝓞ₗ) h H Z hH hZ hV De hD π πo πI z hz
    ((Algebra.ofId 𝓞ₗ (PadicAlgClosure₃ l)).mapMatrix.comp (Algebra.leftMulMatrix (MonoidAlgebra.basis G 𝓞ₗ)))
    ((Matrix.map_injective hi).comp (Algebra.leftMulMatrix_injective _))
  obtain ⟨S,B,C',hS,pair,e⟩ := operator_duality h H Z hH hZ π πo
  have deg (o) (ho : o ∈ S) : 1 ≤ dg p H o.out :=
    (KroneckerEigenvalues.lo h hH ((hS o).mp ho).1).2.1
  refine ⟨S,B,C',hS,pair,?_⟩
  intro R _ _ _ d ρ κ κv hκ hκv
  have t := transfer_duality hi hr ((p^r : ℕ) • A) V S deg B C' (fun b τ => by
    obtain ⟨f,Y,Yv,hf,hm,hy,hv,q,qv⟩ := both_roots h hH hZ hV πo πI z.1
      ((hD _).mp z.2) hz hr a u uv τ
    rw [← q,← qv]
    exact e b τ f Y Yv hf hm hy hv) ρ
  have hp := nu (l := l) (O := 𝓞ₗ) p (fun h' =>
    h.2.1 ((Nat.prime_dvd_prime_iff_eq Fact.out h.1).mp h'))
  have hp' : IsUnit (p : R) := by simpa using hp.map (algebraMap 𝓞ₗ R)
  obtain ⟨unit,eq⟩ := matrix_reversal ρ uv hp' hr
  refine ⟨_,_,a.specialize h hi hH hr ρ κ hκ,u.specialize h hi hH hr ρ κv hκv,unit,?_⟩
  rw [eq,mul_assoc,t,mul_assoc]

open Lean in
run_cmd do
  let axioms ← collectAxioms ``ring_duality
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "ring_duality depends on {ax}"
  logInfo m!"ring_duality uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
