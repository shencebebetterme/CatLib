/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SphericalArithmetic
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCandidates
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusArithmetic

/-! # Exclusion of the 196 primitive spherical-arithmetic candidates -/

@[expose] public section
namespace Papers.Rank4
open CategoryTheory CatLib CatLib.FusionCenter CatLib.SelfDualSphericalization CatLib.RankFour
attribute [local instance] centerRigid

/-- A passing factor has trace at most 48 times its degree. Hence linear
and quadratic factors have small trace, and a cubic has a linear complement
whose trace is close to the trace of the whole quartic. -/
private def smallFactors (q : Coefficients) : List Factor :=
  .quart q ::
  (((List.range 97).flatMap fun (n : ℕ) =>
    let u := (n:ℤ)
    (if q.evalInt u = 0 then [.lin (-u)] else []) ++ quadraticFactorsAt q u) ++
    (List.range 145).flatMap fun (n : ℕ) =>
      let u := -q.cubic - n
      if q.evalInt u = 0 then [cubicComplement q u] else [])

private theorem smallFactors_complete {q : Coefficients} {h : Factor}
    (pos : 0 ≤ -q.cubic) (w : 44 ≤ (9*q.rationalMoment-31/10)*48)
    (member : h ∈ signedFactorCandidates q) (moment : passesSphericalMoments q h = true) :
    h ∈ smallFactors q := by
  have short : h.rootTrace ≤ (h.degree:ℤ)*48 := by
    have upper := (of_decide_eq_true (p := (2*q.rationalMoment-1)*h.rootTrace ≤ h.degree ∧
      (9*q.rationalMoment-31/10)*h.rootTrace ≤ 44*h.degree) moment).2
    apply (Int.cast_le (R := ℚ)).mp
    push_cast
    apply le_of_mul_le_mul_left _ (show 0 < 9*q.rationalMoment - 31/10 by linarith only [w])
    linarith only [upper,mul_le_mul_of_nonneg_right w (Nat.cast_nonneg (α:=ℚ) h.degree)]
  have mem := mem_censusFactors.mpr member
  rw [censusFactors,List.mem_cons] at mem
  rcases mem with rfl | inner
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  obtain ⟨u,hu,choice⟩ := List.mem_flatMap.mp inner
  obtain ⟨n,dn,rfl⟩ := List.mem_map.mp hu
  simp only [Int.ofNat_eq_natCast] at choice short ⊢
  rw [List.mem_range] at dn
  have le : (n:ℤ) ≤ -q.cubic := by omega
  apply List.mem_append.mpr
  rcases List.mem_append.mp choice with linear|quad
  · split at linear
    next eq =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at linear
      rcases linear with rfl|rfl
      · simp only [Factor.rootTrace,Factor.degree,neg_neg] at short
        left
        refine List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩
        simp [eq]
      · simp only [cubicComplement,Factor.rootTrace,Factor.degree] at short
        right
        refine List.mem_flatMap.mpr ⟨(-q.cubic-n).toNat,List.mem_range.mpr (by omega),?_⟩
        have matchU : -q.cubic-((-q.cubic-n).toNat:ℤ) = n := by omega
        simp only [matchU,eq,ite_true,List.mem_singleton]
    next => contradiction
  · have two : h.degree = 2 ∧ h.rootTrace = n := by
      rw [mem_quadraticFactorsAt] at quad
      obtain ⟨pair,hp,rfl⟩ := List.mem_map.mp quad
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp hp
      simp [Factor.degree,Factor.rootTrace]
    left
    exact List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (by omega),List.mem_append_right _ quad⟩

private def arithmeticCertificate (P : Parameters) : Bool :=
  let q := coefficients (gramEntries P)
  decide (0 ≤ -q.cubic ∧ 44 ≤ (9*q.rationalMoment-31/10)*48) &&
    (smallFactors q).all fun h => !(quarticNorm q h && passesSphericalMoments q h &&
      passesSphericalNorm q h)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 900000 in
private theorem arithmeticCertificate_checked :
    sphericalArithmeticRows.all arithmeticCertificate = true := by
  refine check_parts 40 ?_ (check_parts 40 ?_ (check_parts 40 ?_ (check_parts 40 ?_ ?_)))
  all_goals decide +kernel

/-- The divisor norm test and the first two twist moments suffice for
all 196 primitive rows, including the irreducible quartic. -/
theorem primitive_spherical_arithmetic_check :
    sphericalArithmeticRows.all (fun P => !sphericalArithmeticTest P)=true := by
  apply List.all_eq_true.mpr
  intro P mem
  have checked := List.all_eq_true.mp arithmeticCertificate_checked P mem
  rw [arithmeticCertificate,gramEntries_eq] at checked
  obtain ⟨bound,pass⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨pos,w⟩ := of_decide_eq_true bound
  simp only [Bool.not_eq_true',← Bool.not_eq_true]
  intro hit
  obtain ⟨h,member,ok⟩ := List.any_eq_true.mp hit
  obtain ⟨norm,moment⟩ := Bool.and_eq_true_iff.mp ok
  have neg := List.all_eq_true.mp pass h (smallFactors_complete pos w member moment)
  rw [quarticNorm_of_passes norm,moment,norm] at neg
  contradiction

/-- No self-dual complex fusion category with a spherical structure realizes
one of the 196 primitive spherical-character candidates. -/
theorem not_mem_sphericalArithmeticRows {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (p : PivotalStructure C) (hs : p.IsSpherical) :
    Parameters.read (ordinaryTensor e) ∉ sphericalArithmeticRows := by
  classical
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (CategoryTheory.Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (CategoryTheory.Center C))
  obtain ⟨h,mem,_,norm,mom⟩ := actual_spherical_arithmetic_factor sd e hu p hs
  have pass : sphericalArithmeticTest (Parameters.read (ordinaryTensor e))=true :=
    List.any_eq_true.mpr ⟨h,mem,Bool.and_eq_true_iff.mpr ⟨norm,mom⟩⟩
  intro row
  have fail := List.all_eq_true.mp primitive_spherical_arithmetic_check _ row
  simp [pass] at fail

end Papers.Rank4
