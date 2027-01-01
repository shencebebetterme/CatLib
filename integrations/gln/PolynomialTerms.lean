/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:02:20 +08:00
-/
import integrations.gln.WildPolynomial

/-! # Exact degrees and leading coefficients of the polynomial twists -/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular
open Classical Matrix Polynomial PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory ProductFormulaPart05
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]
    {S T : ValuationSubringSet K} {J : Set (GK K)}
    {c : GK K → PadicAlgClosureIntegers₅ l} {D : ClosureValuationSubring K → ℤ}
    {R : Type} [CommRing R] {d u : ℕ}
    {σ : MatrixValuedFunction (GK K) R d} {W : MatrixValuedFunction (GK K) R u}

/-- The degree and leading coefficient are determined by the lower system.
The two Euler products use the same omitted places. -/
def TopComparison (p : ℕ) (Z : ValuationSubringSet K)
    (σ : MatrixValuedFunction (GK K) R d) (W : MatrixValuedFunction (GK K) R u) : Prop :=
  ∃ n t, HasLFunctionTopTerm p ⊤ Z (k1 σ) n t ∧
    HasLFunctionTopTerm p ⊤ Z (k2 σ W) (u * n) (t ^ u)

def PolynomialComparison (p : ℕ) (Z : ValuationSubringSet K)
    (σ : MatrixValuedFunction (GK K) R d) (W : MatrixValuedFunction (GK K) R u) : Prop :=
  ∃ P Q, IsLFunctionQuotient p ⊤ Z (k1 σ) P 1 ∧
    IsLFunctionQuotient p ⊤ Z (k2 σ W) Q 1 ∧ IsUnit P.leadingCoeff ∧
    Q.natDegree = u * P.natDegree ∧ Q.leadingCoeff = P.leadingCoeff ^ u

theorem polynomial_top [Nontrivial R] {Z : ValuationSubringSet K} {κ : GK K → R[X]}
    {n : ℤ} {t : R} {P : R[X]} (a : IsLFunctionQuotient p ⊤ Z κ P 1)
    (h : HasLFunctionTopTerm p ⊤ Z κ n t) :
    n = P.natDegree ∧ t = P.leadingCoeff ∧ IsUnit P.leadingCoeff := by
  obtain ⟨A,Q,b,ua,uq,e,v⟩ := h
  have eq : A = P * Q := by
    ext i
    have m := dvd_mul_of_dvd_right (b.2 (i+1)) P
    have l := dvd_mul_of_dvd_right (a.2 (i+1)) A
    have w := dvd_sub m l
    rw [mul_sub,mul_sub,mul_one,mul_left_comm P A,sub_sub_sub_cancel_left] at w
    exact sub_eq_zero.mp (by rw [← coeff_sub];exact X_pow_dvd_iff.mp w i (by omega))
  subst A
  have nz : P.leadingCoeff * Q.leadingCoeff ≠ 0 := by
    intro r
    have z : P.leadingCoeff = 0 := uq.mul_left_inj.mp (by rw [r,zero_mul])
    rw [leadingCoeff_eq_zero.mp z,zero_mul,leadingCoeff_zero] at ua
    exact ua.ne_zero rfl
  rw [natDegree_mul' nz,Nat.cast_add,add_sub_cancel_right] at e
  rw [leadingCoeff_mul' nz] at v ua
  exact ⟨e,(uq.mul_left_inj.mp v).symm,isUnit_of_mul_isUnit_left ua⟩

theorem open_tensor (a : IsOpenKernelRepresentation ⊤ J σ)
    (b : IsOpenKernelRepresentation ⊤ J W) :
    IsOpenKernelRepresentation ⊤ J (tn σ W) := by
  have m : IsMultiplicativeOn₄ ⊤ (tn σ W) :=
    ⟨by simp [tn,a.1.1,b.1.1],fun g hg h hh => by
      simp only [tn,a.1.2 g hg h hh,b.1.2 g hg h hh,Matrix.mul_kronecker_mul,
        Matrix.reindex_apply,Matrix.submatrix_mul_equiv]⟩
  let f : GK K →* Matrix (Fin (d*u)) (Fin (d*u)) R :=
    ⟨⟨_,m.1⟩,fun g h => m.2 g trivial h trivial⟩
  refine ⟨m,?_,fun g hg j => by simp [tn,a.2.2 g hg j,b.2.2 g hg j]⟩
  simp only [Subgroup.mem_top,true_and]
  change IsOpen (f.ker : Set (GK K))
  apply f.ker.isOpen_of_mem_nhds
  refine Filter.mem_of_superset ((a.2.1.inter b.2.1).mem_nhds
    ⟨⟨trivial,a.1.1⟩,⟨trivial,b.1.1⟩⟩) ?_
  intro g h
  change tn σ W g = 1
  simp [tn,h.1.2,h.2.2]

theorem polynomial_twisting [IsLocalRing R] [Algebra (PadicAlgClosureIntegers₅ l) R]
    (h : IsFunctionFieldCharPrimeToEll l p ka K)
    (z : WildCharacterFrame p T S J c D)
    (hs : IsOpenKernelRepresentation ⊤ (InertiaOff₂ T) σ)
    (hw : IsOpenKernelRepresentation ⊤ (InertiaOff₂ S ∪ J) W)
    (a : TopComparison p (T ∪ S) (sc (ProductFormulaTraceTheory.up R c) σ) W) :
    PolynomialComparison p (T ∪ S) (sc (ProductFormulaTraceTheory.up R c) σ) W := by
  have s : IsOpenKernelRepresentation ⊤ (InertiaOff₂ (T ∪ S) ∪ J) σ := by
    refine ⟨hs.1,hs.2.1,fun g hg j => hs.2.2 g hg ?_⟩
    rcases j with ⟨t,⟨nt,bt⟩,i⟩|e
    · exact ⟨t,⟨nt,fun b => bt (.inl b)⟩,i⟩
    obtain ⟨⟨t,nt,bt,i⟩,_⟩ := z.wi.1 e
    exact ⟨t,⟨nt,z.fin.2.2.1.notMem_of_mem_right bt⟩,i⟩
  have w : IsOpenKernelRepresentation ⊤ (InertiaOff₂ (T ∪ S) ∪ J) W := by
    refine ⟨hw.1,hw.2.1,fun g hg j => hw.2.2 g hg ?_⟩
    rcases j with ⟨t,⟨nt,bt⟩,i⟩|e
    · exact Or.inl ⟨t,⟨nt,fun b => bt (.inr b)⟩,i⟩
    exact Or.inr e
  obtain ⟨P,hp⟩ := wild_polynomial h z s
  obtain ⟨Q,hq⟩ := wild_polynomial h z (open_tensor s w)
  have e : sc (ProductFormulaTraceTheory.up R c) (tn σ W) =
      tn (sc (ProductFormulaTraceTheory.up R c) σ) W := by
    funext g; simp [sc,tn,Matrix.smul_kronecker,Matrix.submatrix_smul]
  rw [e,k1t] at hq
  obtain ⟨n,t,k,b⟩ := a
  obtain ⟨rfl,rfl,v⟩ := polynomial_top hp k
  obtain ⟨i,j,_⟩ := polynomial_top hq b
  exact ⟨P,Q,hp,hq,v,by exact_mod_cast i.symm,j.symm⟩

open Lean in
run_cmd do
  for name in [``polynomial_top, ``open_tensor, ``polynomial_twisting] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular
