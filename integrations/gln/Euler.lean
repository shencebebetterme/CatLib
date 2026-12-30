/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:48:01 +08:00
-/
import integrations.gln.CurvePoints
import AnabelianGeometry.Foundations.LFunctions.FunctionFieldPoleBound.Poles

/-! # Bounding the reciprocal zeros by the zeta function of the curve

Use gln's tame Euler characteristic formula on the given system and on
the constant rank-one system. This eliminates the unspecified Euler
characteristic and cancels the degree of the field of constants.

The normalization of trace sums below uses the same conversion as
AnabelianGeometry/Foundations/LFunctions/FunctionFieldPoleBound/Main.lean
in constantterm/gln (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots LFunctionPoleBound

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l p f t d : ℕ} [Fact l.Prime] {S : Finset (P ka K)}
  {D : Sat ka K (PadicAlgCl l)} {Z P' : Multiset (PadicAlgCl l)}

omit [Finite ka] in
private theorem degree (tf : LFunctionRationality)
    (field : IsFunctionFieldCharPrimeToEll l p ka K) (card : Nat.card ka = p ^ f)
    (hS : S.Nonempty)
    (R : ProductFormulaTraceTheory.MatrixValuedFunction (GK K) (PadicAlgCl l) d)
    (rep : IsEllAdicRepUnramifiedOff ⊤ (B2.sS S) R)
    (hD : ∀ v : P ka K, v.1 ∉ B2.sS S →
      D v = (R (FunctionFieldLFunctionRoots.frX v)⁻¹).charpoly.roots)
    (z : 0 ∉ P') (id : D.IsPartialLFunction₄ (B2.sS S) Z P') :
    ∃ U V, TraceSumsEqPowerSumDifference p ⊤ (B2.sS S) R U V ∧
      (U.card : ℤ) - V.card = (f : ℤ) * (Z.card - (P'.card : ℤ)) := by
  have fin : (B2.sS S).Finite := S.finite_toSet.image _
  have some : ∃ V ∈ B2.sS S, V ≠ ⊤ := hS.elim fun v hv => ⟨_,mS.2 hv,v.2.2⟩
  obtain ⟨X,Y,n,h,e⟩ := LocalFactorRoots.core tf field card fin some rep hD
  have eqn := congrArg Multiset.card (LFunctionPoleBound.eq e.1 n id.1 z
    fun i hi => (e.2 i hi).symm.trans (id.2 i hi))
  refine ⟨_,_,h,?_⟩
  simp only [Multiset.card_add] at eqn
  rw [card_rootMultiset (r1 field card),card_rootMultiset (r1 field card)]
  zify at eqn
  push_cast
  linear_combination -(f : ℤ) * eqn

theorem ZetaBound.degree_le (tf : LFunctionRationality) (ec : TameEulerCharacteristicDegree)
    (field : IsFunctionFieldCharPrimeToEll l p ka K) (card : Nat.card ka = p ^ f)
    (hS : S.Nonempty) (bound : ZetaBound ka K l (B2.sS S) t)
    (σ : Gal K l d) (un : ∀ v : P ka K, σ.Unr v)
    (root : ∀ v ∉ S, σ.HasFrobeniusRootsAt v (D v))
    (z : 0 ∉ P') (id : D.IsPartialLFunction₄ (B2.sS S) Z P') :
    Z.card ≤ d*t + P'.card := by
  have fin : (B2.sS S).Finite := S.finite_toSet.image _
  have some : ∃ V ∈ B2.sS S, V ≠ ⊤ := hS.elim fun v hv => ⟨_,mS.2 hv,v.2.2⟩
  obtain ⟨e,h⟩ := ec l p ka K field ⊤ _ isOpen_univ fin some
  have rep := rc_top_of_unr_outside (S := S) fun v _ => un v
  obtain ⟨U,V,a,b⟩ := degree tf field card hS _ rep (fun v hv =>
    (iv_and_eq_charpoly_roots_of_rt field (root v (mt mS.2 hv))).2) z id
  have eq := h d _ U V rep (by
    rintro g _ ⟨⟨w,_,⟨v,_,hv⟩,i⟩,_⟩
    exact congrArg Units.val (un v w hv.symm g i)) a
  let R := fun _ : GK K => (1 : Matrix (Fin 1) (Fin 1) (PadicAlgCl l))
  have one : IsEllAdicRepUnramifiedOff ⊤ (B2.sS S) R := by
    refine ⟨⟨rfl,fun _ _ _ _ => (one_mul _).symm⟩,continuous_const.continuousOn,
      ⟨⊥,inferInstance,?_⟩,fun _ _ _ => rfl⟩
    intro g hg i j
    simp [R,Subsingleton.elim i j]
  obtain ⟨B,B',nb,u,ub⟩ := bound
  obtain ⟨U',V',a',b'⟩ := degree tf field card hS R one (fun _ _ => by
    simpa [R,Matrix.charpoly_one] using
      (Polynomial.roots_X_sub_C (1 : PadicAlgCl l)).symm) nb u
  have eq' := h 1 _ U' V' one (fun _ _ _ => rfl) a'
  rw [b] at eq
  rw [b',Nat.cast_one,one_mul] at eq'
  have diff : (Z.card : ℤ) - P'.card = d * ((B.card : ℤ) - B'.card) := by
    apply mul_left_cancel₀ (show (f : ℤ) ≠ 0 from by exact_mod_cast (show 0 < f from r1 field card).ne')
    linear_combination eq - (d : ℤ) * eq'
  zify at ub ⊢
  linarith [mul_le_mul_of_nonneg_left (show (B.card : ℤ) - B'.card ≤ t by omega)
    (Int.natCast_nonneg d)]

end CatLib.Frobenius.Gln
