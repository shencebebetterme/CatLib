/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:44:42 +08:00
-/
import integrations.gln.SeriesTorus

/-! # The two column formulas for partial series

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln), AutomorphicForms/WhittakerUnfolding/TwoSides and FourierTransformSide.
The Euler coefficients are taken directly from the partial series.
No rationality is required of the lifted Satake parameters.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

section
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (mx : Mx) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} (hw : HasRankAndHeckeDeterminant F (k + 2) w) (h : Sph F w Wh)
include kf hF h kl mx hw
variable (cc : LocalMatrixFunctionProperty) (hx : x ∉ F.T) (hD : F.D x = 0) {κ} (hκ : Kap F (tp F.pi (a0 F k)) κ) {A : Sat ka K Om} (hA : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V)
  {f : ResidueVectorForm Om x k} (hQ : ∀ y, Q F x A fun g => f g y) (d : ℤ) (G : (Fin (k + 1) → PadicSections.B.HDiv ka K) → Om) (hf : {a | hd a (k + 1) = d ∧ G a ≠ 0}.Finite)
include cc hx hD hκ hA hQ hf
theorem series_sideU (hP : IsVecMulEquivariant f) (hG : ∀ a, hd a (k + 1) = d → G a = κ (tp F.pi a) * oU Wh (tp F.pi a) * LastRowEvaluation f (tp F.pi a)) :
    F.sq ^ (d - hd (a0 F k) (k + 1)) * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * G a =
      (Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * oU Wh (tp F.pi (a0 F k)) * ∑ᶠ m : ℕ, coeff (insert x F.T) (A.mul w) (d - hd (a0 F k) (k + 1) - m * x.deg) *
        OperatorProductCoeff (ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList m f (tp F.pi (a0 F k)) (Pi.single (Fin.last k) 1) := by
  choose! s hs using fun V (hV : V ∉ F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2).exists
  choose! s' hs' using fun V (hV : V ∉ insert x F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (hA V hV).1 (hA V hV).2).exists
  have g1 : tp F.pi (a0 F k) x = 1 := a0_x hx hD
  rw [sat_comm A w, series_side (kEu kf).2 hF hx hκ (AddEquiv.refl _) id (fun _ _ => rfl) (fun _ _ => Iff.rfl) (fun _ => rfl) d _ (fun a => by rw [partial_divisor_sum_add, AddEquiv.refl_apply]; omega)
    (fun V hV => ⟨(weightsAdmissible hw hV).1, (weightsAdmissible hw hV).2, hs V hV⟩) (fun V hV => ⟨(hA V hV).1, (hA V hV).2, hs' V hV⟩)
    (fun V hV => oU_mul_torus_eq kf kl mx hF hw h hV (hs V hV)) (W := LastRowEvaluation f) (fun V hV g μ hg e => by
      simp only [LastRowEvaluation, Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : x = V => hV (e ▸ Finset.mem_insert_self _ _)), mul_one]
      split_ifs; exacts [(hQ _).2 V hV _ (hs' V hV) g μ hg e, (mul_zero _).symm]) G hG hf]
  congr 2; funext m; congr 1
  have := ccP cc (fr_inv (frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD)) (pow_ne_zero _ (sq_ne hF)) (frame hF (kG1 kf) x).1 (weightsAdmissible hw hx).1 (weightsAdmissible hw hx).2 (hs x hx)
    (W := fun h => LastRowEvaluation f (tp F.pi (a0 F k) * Pi.mulSingle x h)) (fun n g hn => by
      simp only [LastRowEvaluation, Pi.mul_apply, Pi.mulSingle_eq_same, g1, one_mul, up_row hn]
      split_ifs
      · rw [Pi.mulSingle_mul, ← mul_assoc, single_comm g1, mul_assoc]
        exact ((hQ _).1 _ _ (up_single x hn) (ad_mul (isAdelicFamily_tp_of_units _ _) (ad_single _ _))).trans (by rw [unipotentCharacter_mulSingle, ps_inv]; rfl)
      · simp)
    (fun g u hu => by simp only [Pi.mulSingle_mul, ← mul_assoc]; exact wp_rk hP _ hu) m (L := ((w x).map (· / F.sq ^ (k * x.deg))).toList)
    (by rw [Multiset.coe_toList, ← pow_mul, mul_comm])
  refine this.trans ((hecke_power_sum_lastRowEvaluation f g1 _ m 1 ((mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).1 _)).trans ?_)
  rw [Pi.mulSingle_one, mul_one]; refine congrArg _ (funext fun j => ?_)
  exact (congrFun (congrFun residueMatrix_one₂ _) j).trans (by simp [one_apply, Pi.single_apply, eq_comm])
theorem series_sideV (hP : IsMulVecEquivariant f) (c) (hG : ∀ a, hd a (k + 1) = d → G a = κ (tp F.pi a) * oV F Wh (tp F.pi a) * InverseFirstColumnEvaluation c f (tp F.pi a)) :
    F.sq ^ (hd (a0 F k) (k + 1) - d) * ∑ᶠ (a) (_ : hd a (k + 1) = d), (Nat.card ka : Om) ^ de a * G a =
      (Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * ∑ᶠ m : ℕ, coeff (insert x F.T) (A.mul w).inv (hd (a0 F k) (k + 1) - d - m * x.deg) *
        OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList m f (tp F.pi (a0 F k)) (Pi.single 0 c) := by
  choose! s hs using fun V (hV : V ∉ F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2).exists
  choose! s' hs' using fun V (hV : V ∉ insert x F.T) => (kl.2.2.2.2.2.2.2.2.2.1 Om _ _ (hA V hV).1 (hA V hV).2).exists
  have g1 : tp F.pi (a0 F k) x = 1 := a0_x hx hD
  have hw' : ∀ V ∉ F.T, (w.inv V).card = k + 2 ∧ 0 ∉ w.inv V ∧ SymmetricFunctionAlgebra.IsSch (w.inv V) fun a => s V (ng a) := fun V hV =>
    ⟨by simp [Sat.inv, (weightsAdmissible hw hV).1], by simp [Sat.inv, (weightsAdmissible hw hV).2], isSch_map_inv_comp_ng (weightsAdmissible hw hV).1 (weightsAdmissible hw hV).2 (hs V hV)⟩
  rw [sat_inv A w, series_side (kEu kf).2 hF hx hκ negRevEquiv ng (fun _ _ => funext fun _ => (Finsupp.single_neg _ _).symm)
    (fun a V => ⟨fun e i => by simpa [negRevEquiv] using e i.rev, fun e i => by simp [negRevEquiv, e]⟩) dl_ng_eq_dl d _ (fun a => by rw [partial_divisor_sum_add, hd_negRevEquiv]; omega)
    hw' (A := A.inv) (s' := fun V a => s' V (ng a)) (fun V hV => ⟨by simp [Sat.inv, (hA V hV).1], by simp [Sat.inv, (hA V hV).2], isSch_map_inv_comp_ng (hA V hV).1 (hA V hV).2 (hs' V hV)⟩)
    (fun V hV => oV_mul_torus_eq kf kl mx hF hw h hV (hs V hV)) (W := InverseFirstColumnEvaluation c f) (fun V hV g μ hg e => by
      simp only [InverseFirstColumnEvaluation, Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : x = V => hV (e ▸ Finset.mem_insert_self _ _)), mul_one]
      split_ifs; exacts [dl_ng_eq_dl μ ▸ (hQ _).2 V hV _ (hs' V hV) g (ng μ) hg e, (mul_zero _).symm]) G hG hf, oV_tp_a0_eq_one mx h, mul_one]
  congr 2; funext m; congr 1
  have := ccM cc (fr_inv (frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD)) (pow_ne_zero _ (sq_ne hF)) (frame hF (kG1 kf) x).1 (hw' x hx).1 (hw' x hx).2.1 (hw' x hx).2.2
    (W := fun h => InverseFirstColumnEvaluation c f (tp F.pi (a0 F k) * Pi.mulSingle x h)) (fun n g hn => by
      simp only [InverseFirstColumnEvaluation, Pi.mul_apply, Pi.mulSingle_eq_same, g1, one_mul, up_col hn]
      split_ifs
      · rw [Pi.mulSingle_mul, ← mul_assoc, single_comm g1, mul_assoc]
        exact ((hQ _).1 _ _ (up_single x hn) (ad_mul (isAdelicFamily_tp_of_units _ _) (ad_single _ _))).trans (by rw [unipotentCharacter_mulSingle, ps_inv]; rfl)
      · simp)
    (fun g u hu => by simp only [Pi.mulSingle_mul, ← mul_assoc]; exact Wm_mul_mulSingle_of_mem_Kx hP _ _ hu) m (L := ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList)
    (by rw [Multiset.coe_toList, ← pow_mul, mul_comm x.deg, Sat.inv, Multiset.map_map]; simp only [mul_inv, div_eq_mul_inv]; rfl)
  refine this.trans ((Pw_Wm_eq_Pw_Rm c f g1 _ m 1 fun j => (mem_Kg_iff_integral_and_inv_integral.1 (one_mem _)).2 j _).trans ?_)
  rw [Pi.mulSingle_one, mul_one, inv_one]; refine congrArg _ (funext fun j => ?_)
  exact (congrArg (· * c) (congrFun (congrFun residueMatrix_one₂ j) 0)).trans (by simp [one_apply, Pi.single_apply])
end

section
open DoubleCosetMass
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ} {F : AdditiveCharacterFrame ka K Om} {x : P ka K}
variable (kf : CuspFormHypothesesConjunction) (kl : LocalAlgebraFacts) (mx : Mx) (hF : F.IsAdmissibleAdditiveCharacterFrame) {w : Sat ka K Om} {Wh : Fam ka K (k + 2) → Om} (hw : HasRankAndHeckeDeterminant F (k + 2) w) (h : Sph F w Wh) (hx : x ∉ F.T)
include mx h hx
variable {τ : Fam ka K (k + 1)} (t1 : ∀ V, V ≠ F.v → τ V = zD F k V)
variable (cc : LocalMatrixFunctionProperty) (hD : F.D x = 0) {κ : Fam ka K (k + 1) → Om} (hκ : Kap F (tp F.pi (a0 F k)) κ) {A : Sat ka K Om} (hA : ∀ V ∉ insert x F.T, (A V).card = k + 1 ∧ 0 ∉ A V)
  {W : ResidueVectorForm Om x k} (hQ : ∀ y, Q F x A fun g => W g y) (hE : IsMulVecEquivariant W) (d : ℤ) {cV : Om} (ev : FourierSideEigenvalueCondition hF κ cV)
include kf kl hw cc hD hκ hA hQ hE ev
theorem series_cl1 (hf : HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F 1 Wh κ W ξ) g) :
    F.sq ^ (d - hd (a0 F k) (k + 1)) * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F 1 Wh κ W ξ) g) =
      cV * ((Nat.card ka : Om) ^ de (a0 F k) * κ (tp F.pi (a0 F k)) * oU Wh (tp F.pi (a0 F k)) * ∑ᶠ m : ℕ, coeff (insert x F.T) (A.mul w) (d - hd (a0 F k) (k + 1) - m * x.deg) *
        OperatorProductCoeff (ResidueVectorHeckeSum F x) ((w x).map (· / F.sq ^ (k * x.deg))).toList m (FT F x 1 W) (tp F.pi (a0 F k)) (Pi.single (Fin.last k) 1)) := by
  obtain ⟨e1, e2⟩ := ev d _ hf (fun n g hn => finsum_congr fun ξ => cut_up hn _ _ _ (Ph_left_mul_of_up mx h (Or.inl rfl) hκ hQ ξ n g hn)) fun g hg => by
    obtain ⟨ξ, e⟩ := ex_ne hg
    exact ⟨(cut_ne e).1, (cut_ne e).2.1, right_ne_zero_of_mul (left_ne_zero_of_mul (cut_ne e).2.2)⟩
  rw [e2, mul_left_comm, series_sideU kf kl mx hF hw h cc hx hD hκ hA (fourierTransform_mem_of_forall_mem hQ 1) d _ e1 (hE.ft 1) fun a ha => ?_]
  simp only [degreeCutoff_apply_torusPoint hF ha, WhittakerResidueColumnValue, whittakerColumn_one mx h hx (isAdelicFamily_tp_of_units _ _)]
  by_cases z : oU Wh (tp F.pi a) = 0
  · simp [z]
  · have i1 := last_row_integral_of_oU_ne_zero kf kl mx hF hw h hx hD z
    rw [LastRowEvaluation, ite_eq_left i1, Cv.FT, mul_finsum]
    refine finsum_congr fun ξ => ?_
    have := residueCharacter_red_eq_div_uniformizer hF (frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD) (sum_mem fun j (_ : j ∈ Finset.univ) => mul_mem (i1 j) (lift_mem (ξ j)))
    simp only [red_dot i1 fun j => lift_mem (ξ j), red_lift, Finset.sum_div, mul_div_assoc] at this
    simp only [mulVec, dotProduct, Units.val_one, Int.cast_one, one_mul, this]; ring
variable (ta : IsAdelicFamily τ) {e : ℤ} (td : IsDeg τ e) (t2 : NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (τ F.v)) {C η : Om} (hC : C ≠ 0) (hη : η ≠ 0) {s : ℤˣ}
  (tw : ∀ g ξ, W (g * τ) ξ = η * W g ((-((s : ℤ) : Lo.κ x.1)) • ξ)) (hκ' : Kap F (tp F.pi (a0 F k) * τ) fun g => C * κ (g * τ⁻¹))
include ta td t1 t2 hC hη tw hκ'
theorem series_cl2 (h0 : ∀ ξ, ξ ≠ 0 → ∀ g, W g ξ = 0) (hf : HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ) g) :
    F.sq ^ (hd (a0 F k) (k + 1) - (d - e)) * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ) g) =
      cV * ((Nat.card ka : Om) ^ de (a0 F k) * (C * η * κ (tp F.pi (a0 F k))) * ∑ᶠ m : ℕ, coeff (insert x F.T) (A.mul w).inv (hd (a0 F k) (k + 1) - (d - e) - m * x.deg) *
        OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList m W (tp F.pi (a0 F k)) (Pi.single 0 0)) := by
  have := hF.1.2.2.1
  obtain ⟨f1, f2⟩ := ms_comp_mul_right kf.1 τ (tau_J0 t1 t2) hf
  obtain ⟨e1, e2⟩ := ev (d - e) _ f1 (fun n g hn => finsum_congr fun ξ => by rw [mul_assoc]; exact cut_up hn _ _ _ (Ph_left_mul_of_up mx h (Or.inr rfl) hκ' hQ ξ n _ hn)) fun g hg => by
    obtain ⟨ξ, e⟩ := ex_ne hg
    rw [cut_mul ta td] at e
    exact ⟨(cut_ne e).1, (cut_ne e).2.1, by simpa using right_ne_zero_of_mul (right_ne_zero_of_mul (left_ne_zero_of_mul (cut_ne e).2.2))⟩
  rw [← f2, e2, mul_left_comm, series_sideV kf kl mx hF hw h cc hx hD (kap_smul hκ (mul_ne_zero hC hη)) hA hQ (d - e) _ e1 hE 0 fun a ha => ?_]
  simp only [cut_mul ta td, degreeCutoff_apply_torusPoint hF ha]
  have := whittakerColumn_resLift_red_div (x := x) mx h (Or.inr rfl) hF (ad_mul (isAdelicFamily_tp_of_units F.pi a) ta) (v := 0) fun _ => zero_mem _
  simp only [Pi.zero_apply, red_zero, zero_div] at this
  rw [finsum_eq_single _ 0 fun ξ hξ => by rw [WhittakerResidueColumnValue, h0 ξ hξ, mul_zero], WhittakerResidueColumnValue, tw, smul_zero, mul_inv_cancel_right]
  simp only [Pi.zero_apply]
  rw [this.trans (whittakerColumn_cyclicPermMatrix_zero mx h t1 (isAdelicFamily_tp_of_units _ _))]
  by_cases z : oV F Wh (tp F.pi a) = 0
  · simp [z]
  · rw [InverseFirstColumnEvaluation, ite_eq_left (inv_first_column_integral_of_oV_ne_zero kf kl mx hF hw h hx hD z)]
    simp only [mul_zero, ← Pi.zero_def]; ring
theorem series_cl3 (tj : TransformsByLevelCharacter₂ hF W) (h0 : ∀ g, W g 0 = 0) (hf : ∀ ξ, HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup₃ ka K k) (AdelicCongruenceSubgroup _ (lvl F x)) (cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ))) :
    F.sq ^ (hd (a0 F k) (k + 1) - (d - (e + (k + 2) * x.deg))) * ms (RationalUnipotentSubgroup₃ ka K k) (J0 hF _) (fun g => ∑ᶠ ξ, cut d (WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W ξ) g) =
      cV * ((Nat.card ka : Om) ^ de (a0 F k) * (C * η * (w x).prod * κ (tp F.pi (a0 F k))) * ∑ᶠ m : ℕ, coeff (insert x F.T) (A.mul w).inv (hd (a0 F k) (k + 1) - (d - (e + (k + 2) * x.deg)) - m * x.deg) *
        OperatorProductCoeff (ResidueFormHeckeOperator F x) ((w x).map fun y => (y * F.sq ^ (k * x.deg))⁻¹).toList m (FT F x (-1) (ResidueVectorTransform F x W)) (tp F.pi (a0 F k) * Pi.mulSingle x (Lo.pw (F.pi x) 1)) (Pi.single 0 ((s : ℤ) : Lo.κ x.1))) := by
  have := hF.1.2.2.1
  have xv := (ne_and_notMem_of_notMem_places hx).1
  have fr := frame0 hF (kG1 kf) (ne_and_notMem_of_notMem_places hx).2 hD
  have ch : Lo.Chain := kl.2.2.2.2.2.1
  obtain ⟨⟨s1, s2, s3⟩, s4⟩ := sgn_facts (x := x) s
  have s5 := left_ne_zero_of_mul_eq_one s4
  obtain ⟨j1, j2, -, j4, -⟩ := JN_J0_inclusions_and_relIndex (k := k) kf hF hx
  have pj := Ph_right_mul_of_mem_J0 mx h (Or.inr rfl) hκ' tj
  have pn := Ph_left_mul_of_up mx h (Or.inr rfl) hκ' hQ
  have p0 : ∀ g, WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W 0 g = 0 := fun g => by rw [WhittakerResidueColumnValue, h0, mul_zero]
  have cz : ∀ g : Fam ka K (k + 1), Pi.mulSingle x (Lo.pw (F.pi x) 1) * g = g * Pi.mulSingle x (Lo.pw (F.pi x) 1) := fun g => by
    rw [single_conj g, show g x * Lo.pw (F.pi x) 1 = _ from (pw_const_mul_eq_mul_pw_const 1 _).symm, mul_inv_cancel_right]; rfl
  have tx : τ x = 1 := (t1 x xv).trans (centralDivisorElement_apply_eq_one hD)
  have ev1 : ∀ g, IsAdelicFamily g → WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1))) (g * (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)))) =
      C * η * (w x).prod * κ g * oV F Wh g * (F.ps x (-((s : ℤ) : K) * (g x)⁻¹.val (Fin.last k) 0 / F.pi x) *
        W (g * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1))) (Pi.single (Fin.last k) 1)) := fun g hg => by
    have a := whittakerColumn_resLift_red_div (x := x) mx h (Or.inr rfl) hF (ad_mul hg (ad_mul ta (ad_single x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1))))) (v := Pi.single (Fin.last k) (-((s : ℤ) : K))) fun i => by
      rw [Pi.single_apply]; split_ifs; exacts [s2, zero_mem _]
    have b : ∀ i, red x ((Pi.single (Fin.last k) (-((s : ℤ) : K)) : Fin (k + 1) → K) i) = (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1)) : Fin (k + 1) → _) i := fun i => by
      rw [Pi.single_apply, Pi.single_apply]; split_ifs; exacts [s3, red_zero]
    have c : (fun i => (Pi.single (Fin.last k) (-((s : ℤ) : K)) : Fin (k + 1) → K) i / F.pi x) = Pi.single (Fin.last k) (-((s : ℤ) : K) / F.pi x) := funext fun i => by
      rw [Pi.single_apply, Pi.single_apply]; split_ifs; exacts [rfl, zero_div _]
    simp only [b, c] at a
    rw [WhittakerResidueColumnValue, a, whittakerColumn_single_last_eq_char_mul_prod kf mx hF h hx t1 hD hg s1, single_comm tx, ← mul_assoc g, tw, mul_inv_cancel_right, ← Pi.single_smul, smul_eq_mul, s4,
      kap_congr hκ (g' := g) fun z hz => by rw [Pi.mul_apply, Pi.mulSingle_eq_of_ne (fun e : z = x => hx (e ▸ hz)), mul_one]]
    ring
  generalize WhittakerResidueColumnValue F (cy (k + 2) K) Wh (fun g => C * κ (g * τ⁻¹)) W = Φ at *
  have la : AdelicCongruenceSubgroup (k + 1) (lvl F x) ≤ MulVecStabilizerSubgroup hF (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1))) := fun u hu => ⟨j2 hu, by rw [(lvl_J0 hF (kG1 kf) hx ((j1 u).1 hu)).2.1, one_mulVec]⟩
  have lb : AdelicCongruenceSubgroup (k + 1) (lvl F x) ≤ VecMulStabilizerSubgroup (x := x) hF (Pi.single (Fin.last k) 1) := fun u hu => ⟨j2 hu, by rw [(lvl_J0 hF (kG1 kf) hx ((j1 u).1 hu)).2.1, vecMul_one]⟩
  have ra : ∀ ξ, MulVecStabilizerSubgroup (x := x) hF ξ ≤ J0 hF (k + 1) := fun _ _ h => h.1
  have rb : ∀ ξ, VecMulStabilizerSubgroup (x := x) hF ξ ≤ J0 hF (k + 1) := fun _ _ h => h.1
  have fa := (ms_eq_ix_mul_ms kf.1 kf.2.2.1 la (fun z => j4 (Subgroup.relIndex_eq_zero_of_le_right (ra _) z)) (hf (Pi.single (Fin.last k) (-((s : ℤ) : Lo.κ x.1))))
    fun g u hu => cut_J hu.1 d g fun hg => by rw [pj _ g hg u hu.1, hu.2]).1
  have ma := ((kf.2.2.1 _ Om _ (J0 hF _) _ (ra _) (fun z => j4 (Subgroup.relIndex_eq_zero_of_le_left la z)) _).2 fa).2
  rw [show hk _ _ _ = _ from funext fun g => hk_Ja_eq_finsum xv (Fin.last k) s5 _ g (fun ξ => cut d (Φ ξ) g) (by simp [cut, p0]) fun u hu => cut_J hu d g fun hg => pj _ g hg u hu] at ma
  obtain ⟨fb, mb⟩ := ms_comp_mul_right kf.1 _ (jab xv t1 t2 (Fin.last k) s5) fa
  obtain ⟨f1, f2⟩ := (kf.2.2.1 _ Om _ (J0 hF _) _ (rb _) (fun z => j4 (Subgroup.relIndex_eq_zero_of_le_left lb z)) _).2 fb
  have sa := ad_mul ta (ad_single x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)))
  have sd : IsDeg (τ * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1))) (e + (k + 2) * x.deg) := by
    have := isDeg_tp_hd hF.2.1 (sg x (Pi.single (Fin.last k) 1 + 1))
    rw [tp_sg_eq_mulSingle, hd_sg_eq_sum_mul_deg] at this
    refine deg_mul td (by convert this using 2; simp [Finset.sum_add_distrib]; ring)
  have kj : ∀ g, ∀ u ∈ J0 hF (k + 1), κ (g * u) = F.ps F.v (ell (F.pi F.v) (u F.v)) * κ g := fun g u hu => hκ.2.2.2.1 _ _ (fun z _ => hu.1 z) hu.2
  obtain ⟨e1, e2⟩ := ev (d - (e + (k + 2) * x.deg)) _ f1 (fun n g hn => finsum_congr fun c => finsum_congr fun _ => by
      simp only [mul_assoc n]; exact cut_up hn _ _ _ (pn _ n _ hn)) fun g hg => by
    obtain ⟨c, e⟩ := ex_ne hg
    obtain ⟨hc, e⟩ := ex_ne e
    dsimp only at e
    rw [cut_mul sa sd, cut_mul (ad_K hc.1) (deg_K hc.1), sub_zero] at e
    obtain ⟨a, b, e⟩ := cut_ne e
    refine ⟨a, b, fun z => e ?_⟩
    rw [ev1 _ (ad_mul a (ad_K hc.1)), kj g _ hc, z]; simp
  have jp := eqP_JJ_of_eqM ch fr hE h0
  have hQ' : ∀ y, Q F x A fun g => FT F x (-1) (ResidueVectorTransform F x W) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) y := fun y =>
    q_tr (W := fun g => FT F x (-1) (ResidueVectorTransform F x W) g y) (fourierTransform_mem_of_forall_mem (residueVectorTransform_mem_of_forall_mem ch fr hE h0 hQ) (-1) y) (Lo.pw (F.pi x) 1)
  have hE' : IsMulVecEquivariant fun g => FT F x (-1) (ResidueVectorTransform F x W) (g * Pi.mulSingle x (Lo.pw (F.pi x) 1)) := fun g u hu ξ => by
    beta_reduce; rw [mul_assoc g, ← cz (Pi.mulSingle x u), ← mul_assoc g, jp.ft (-1) _ u hu]
  have hk2 := kap_smul hκ (mul_ne_zero (mul_ne_zero hC hη) (Multiset.prod_ne_zero (weightsAdmissible hw hx).2))
  have E := ma.trans (mb.symm.trans (f2.symm.trans e2))
  generalize hf' : hk (Om := Om) (VecMulStabilizerSubgroup (x := x) hF (Pi.single (Fin.last k) 1)) _ _ = f' at E e1
  simp only [← Pw_Rm_central_translate _ cz]
  have S := fun (f : ResidueVectorForm Om x k) (hE' : IsMulVecEquivariant f) (hQ' : ∀ y, Q F x A fun g => f g y) => series_sideV kf kl mx hF hw h cc hx hD hk2 hA
    hQ' _ (fun a => f' (tp F.pi a)) e1 hE' ((s : ℤ) : Lo.κ x.1)
  rw [E, mul_left_comm _ cV, S _ hE' hQ' fun a ha => ?_]

  have ga := isAdelicFamily_tp_of_units F.pi a
  rw [← hf', hk_Jb_of_row_vector_function xv _ _ _ (fun y => C * η * (w x).prod * κ (tp F.pi a) * oV F Wh (tp F.pi a) * (residueAdditiveCharacter F x ((((-1 : ℤˣ) : ℤ) : Lo.κ x.1) *
    ((fun j => red x ((tp F.pi a x)⁻¹.val j 0) * ((s : ℤ) : Lo.κ x.1)) ⬝ᵥ y)) * ResidueVectorTransform F x W (tp F.pi a * Pi.mulSingle x (Lo.pw (F.pi x) 1)) y))
    (by simp only [(residueVectorTransform_vecMul_residueMatrix_inv ch fr hE h0 _).1, mul_zero]) fun u hu => ?_, ← mul_finsum]
  · by_cases z : oV F Wh (tp F.pi a) = 0
    · simp [z]
    · rw [InverseFirstColumnEvaluation, ite_eq_left (inv_first_column_integral_of_oV_ne_zero kf kl mx hF hw h hx hD z)]; rfl
  · rw [cut_mul sa sd, cut_mul (ad_K hu.1) (deg_K hu.1), sub_zero, degreeCutoff_apply_torusPoint hF ha, ev1 _ (ad_mul ga (ad_K hu.1)), oV_mul_of_mem_Kx mx h ga hu.1, (residueVectorTransform_vecMul_residueMatrix_inv ch fr hE h0 _).2 _ (hu.1 x), kj _ _ hu]
    by_cases z : oV F Wh (tp F.pi a) = 0
    · simp [z]
    obtain ⟨c1, c2⟩ := col_mul (inv_first_column_integral_of_oV_ne_zero kf kl mx hF hw h hx hD z) (mem_Kg_iff_integral_and_inv_integral.1 (hu.1 x)).2 ((s : ℤ) : Lo.κ x.1)
    have hu' := mul_mem (inv_mem (single_J0 hF xv (hu.1 x))) hu
    have t := tj _ (ad_mul (ad_mul ga (ad_single x (Lo.pw (F.pi x) 1))) (ad_single x (u x * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1)))) _ hu' (Pi.single (Fin.last k) 1)
    have q : tp F.pi a * Pi.mulSingle x (Lo.pw (F.pi x) 1) * Pi.mulSingle x (u x * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1)) * ((Pi.mulSingle x (u x))⁻¹ * u) =
        tp F.pi a * u * Pi.mulSingle x (Lo.pw (F.pi x) (Pi.single (Fin.last k) 1 + 1)) := funext fun V => by
      by_cases e : V = x
      · subst e
        simp only [Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, inv_mul_cancel, mul_one, uniformizerDiagonal_add, mul_assoc]
        rw [show Lo.pw (F.pi V) 1 * _ = _ from pw_const_mul_eq_mul_pw_const 1 _, mul_assoc]; rfl
      · simp [e]
    simp only [q, Pi.mul_apply, Pi.inv_apply, Pi.mulSingle_eq_same, inv_mul_cancel, residueMatrix_one₂, one_mulVec, Pi.mulSingle_eq_of_ne xv.symm, inv_one, one_mul] at t
    have r := red_dot (k := 1) (fun _ => s2) fun _ => c1 (Fin.last k)
    simp only [Fin.sum_univ_one, s3] at r
    rw [t, Pi.mul_apply, ← residueCharacter_red_eq_div_uniformizer hF fr (mul_mem s2 (c1 _)), r, dotProduct_comm, ← dotProduct_mulVec, ← c2, single_dotProduct]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, one_mul, neg_mul, mul_comm ((s : ℤ) : Lo.κ x.1)]
    linear_combination (C * η * (w x).prod * κ (tp F.pi a) * oV F Wh (tp F.pi a) * residueAdditiveCharacter F x (-(red x ((tp F.pi a x * u x)⁻¹.val (Fin.last k) 0) * ((s : ℤ) : Lo.κ x.1))) *
      W (tp F.pi a * Pi.mulSingle x (Lo.pw (F.pi x) 1) * Pi.mulSingle x (u x * Lo.pw (F.pi x) (Pi.single (Fin.last k) 1))) (Pi.single (Fin.last k) 1)) * ps_neg F F.v (ell (F.pi F.v) (u F.v))
end

open Lean in
run_cmd do
  for name in [``series_cl1, ``series_cl2, ``series_cl3] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
