/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:50:22 +08:00
-/
import integrations.gln.CurveCocycles
import CatLib.FusionCategory.Frobenius.ArithmeticCoefficients

/-! # Trace formula on a punctured curve in continuous group cohomology

Here the constant field has cardinality p^r, so the degree n in the
absolute trace formula is r times the degree over that field. The
factor r counts conjugate copies of the constant field.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open External.Companion PadicSections PadicSections.G
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory
open Module Matrix
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {A M V : Type} [Group A] [TopologicalSpace A] [Group M] [TopologicalSpace M]
  {p ℓ : ℕ} [Fact ℓ.Prime]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {κ : ℂ ≃+* PadicAlgCl ℓ} {ρ : Representation ℂ A V}
local notation "L" => PadicAlgCl ℓ

variable (κ ρ) in
def FiniteCoefficients : Prop :=
  ∃ E : IntermediateField ℚ_[ℓ] L, FiniteDimensional ℚ_[ℓ] E ∧
    ∀ a i j, matrixPlace V κ (ρ a) i j ∈ E

theorem finiteCoefficients {G : Type} [Group G] [Group.FG G]
    {φ : M ≃ₜ* M} {s : G →* M} (d : DenseRange s) (B : ArithmeticAction φ)
    {π : Representation ℂ B.Total V} (c : PlaceContinuous κ.toRingHom π) :
    FiniteCoefficients κ π :=
  B.finite_coefficients d (M := (Units.coeHom _).comp (adicMatrices κ π))
    (adicMatrices.cont (κ := κ) c)

namespace AffineCurve
variable {i : M →* A} (C : AffineCurve i p)

theorem adic (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ) :
    IsEllAdicRepUnramifiedOff ⊤ C.Z (C.dualMatrix κ ρ) := by
  obtain ⟨E,f,m⟩ := e
  refine ⟨⟨?_,?_⟩,?_,⟨E,f,fun g _ j k => m (C.map g⁻¹) k j⟩,?_⟩
  · simp only [dualMatrix,inv_one,map_one,transpose_one]
  · intro g _ h _
    simp only [dualMatrix,_root_.mul_inv_rev,map_mul,transpose_mul]
  · exact ((adicMatrices.cont (κ := κ) c).comp (C.cont.comp continuous_inv)).matrix_transpose.continuousOn
  · intro g _ hg
    rw [dualMatrix,map_inv,C.unr g hg,inv_one,map_one,map_one,transpose_one]

variable [Fact p.Prime] [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A]

set_option backward.isDefEq.respectTransparency false in
theorem trace_of_TM (tm : TM) (hp : ℓ ≠ p) (N : NormalInclusion i)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (F : GK C.K) (n r : ℕ) (hn : 1 ≤ n)
    (frob : ∀ x ∈ kSet (K := C.K) p, F x = x ^ p ^ n)
    (card : Nat.card {x // x ∈ kSet (K := C.K) p ∧
      ∀ g ∈ (⊤ : Subgroup (GK C.K)), g x = x} = p ^ r) :
    sn p ⊤ C.Z (fun g => (C.dualMatrix κ ρ g).trace) n =
      r * (p : L) ^ n * κ (LinearMap.trace ℂ _ ((N.coefficients ρ).h0 (C.map F)) -
        LinearMap.trace ℂ _ ((N.coefficients ρ).h1
          (κ := κ.toRingHom) (c.comp N.continuous) (C.map F))) := by
  obtain ⟨fin,h⟩ := tm ℓ p C.k C.K
    ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩ ⊤ C.Z _ (C.dualMatrix κ ρ)
    isOpen_univ C.few C.puncture (C.adic c e)
  obtain ⟨T,ht,eq⟩ := h F (Subgroup.mem_top F) n r hn frob card
  have : FiniteDimensional ℂ (adicCocycles κ.toRingHom (pull ρ i)) :=
    Module.Finite.of_injective (C.liftMap κ ρ N) (C.lift_injective κ ρ N)
  have cop := (Nat.coprime_primes (Fact.out : ℓ.Prime) (Fact.out : p.Prime)).mpr hp
  rw [eq,du_matrix,matrixPlace.trace,trace_semilinear
    (V := adicCocycles κ.toRingHom (pull ρ i)) (W := C.Cycles κ ρ)
    κ (C.equiv κ ρ N cop) ((N.coefficients ρ).z1 κ.toRingHom (C.map F)) T
    (C.intertwine κ ρ N cop F T ht),← map_sub,
    (N.coefficients ρ).alternating_trace (κ := κ.toRingHom) (c.comp N.continuous)]

/-- An arithmetic Frobenius for the full field of constants. -/
structure Constants where
  r : ℕ
  pos : 1 ≤ r
  card : Nat.card {x // x ∈ kSet (K := C.K) p ∧
    ∀ g ∈ (⊤ : Subgroup (GK C.K)), g x = x} = p ^ r
  lift : GK C.K
  powers : ∀ n, ∀ x ∈ kSet (K := C.K) p, (lift ^ n) x = x ^ p ^ (r * n)

omit [Fact ℓ.Prime] [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A] in
theorem frobenius (hp : ℓ ≠ p) : Nonempty C.Constants := by
  obtain ⟨r,h,card,_,F,_,u⟩ := Corestriction₂.cst
    (show IsFunctionFieldCharPrimeToEll ℓ p C.k C.K from
      ⟨Fact.out,hp,inferInstance,inferInstance,C.global⟩) ⊤ isOpen_univ
  exact ⟨⟨r,h,card,F,u⟩⟩

/-- Sum of traces at geometric Frobenius elements, using absolute degrees. -/
def pointSum (f : A → ℂ) (n : ℕ) : ℂ :=
  ∑ᶠ (o : PlaceOrbitQuotient (⊤ : Subgroup (GK C.K)))
      (_ : IsPlaceOff C.Z o.out ∧ dg p ⊤ o.out ∣ n),
    dg p ⊤ o.out * f (C.map ((fr p ⊤ o.out)⁻¹ ^ (n / dg p ⊤ o.out)))

variable (κ ρ) in
omit [Fact p.Prime] [T2Space M] [CompactSpace M] [T2Space A] [IsTopologicalGroup A] in
theorem pointSum_place (n : ℕ) :
    κ (C.pointSum (fun g => character ρ g⁻¹) n) =
      sn p ⊤ C.Z (fun g => (C.dualMatrix κ ρ g).trace) n := by
  simp only [pointSum,AddEquivClass.map_finsum,map_mul,map_natCast,sn,dualMatrix,
    trace_transpose,matrixPlace.trace,character,map_inv]

theorem power_trace_of_TM (tm : TM) (hp : ℓ ≠ p) (N : NormalInclusion i)
    (c : PlaceContinuous κ.toRingHom ρ) (e : FiniteCoefficients κ ρ)
    (F : C.Constants) (n : ℕ) (hn : 1 ≤ n) :
    C.pointSum (fun g => character ρ g⁻¹) (F.r*n) =
      F.r * ((p : ℂ) ^ F.r) ^ n *
        (LinearMap.trace ℂ _ (((N.coefficients ρ).h0 (C.map F.lift)) ^ n) -
         LinearMap.trace ℂ _ (((N.coefficients ρ).h1
          (κ := κ.toRingHom) (c.comp N.continuous) (C.map F.lift)) ^ n)) := by
  apply κ.injective
  rw [C.pointSum_place,C.trace_of_TM tm hp N c e (F.lift ^ n) _ F.r
    (Nat.mul_pos F.pos hn) (F.powers n) F.card,pow_mul]
  simp only [map_mul,map_pow,map_natCast]

end AffineCurve
end CatLib.Frobenius.Gln
