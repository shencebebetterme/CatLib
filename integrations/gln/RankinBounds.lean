/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 20:45:19 +08:00
-/
import integrations.gln.Euler
import integrations.gln.TameCompanions
import AnabelianGeometry.Foundations.GaloisRepresentations.Purity.Part01

/-! # Effective Rankin–Selberg comparisons on curves

Apply the function-field Langlands correspondence to a representation
and its conjugate. Use gln's pole classification for the main term,
its weight theorem for the remaining roots, and its tame Euler formula
to compare the number of roots with the zeta function of the curve.

The tensor and dual comparisons use the constructions in
AnabelianGeometry/Foundations/GaloisRepresentations/FunctionField/Part02.lean
in constantterm/gln (Apache 2.0, see LICENSES/gln).
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open MultisetOfRthRoots LocalFactorRoots AugmentationRepresentation LFunctionPoleBound
open Rankin

/-- The function-field results applied below are all proved in gln. -/
structure CurveTheorems : Prop where
  differentials : FunctionFieldLFunctionRoots.WeilDifferentialExists
  cusp : CuspFormHypothesesConjunction
  langlands : LC
  tensor : K0
  weight : W2
  rational : ProductFormulaTraceTheory.LFunctionRationality
  euler : TameEulerCharacteristicDegree
  factors : LocalFactors

variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
  {l p t d b C m : ℕ} [Fact l.Prime] {S : Finset (P ka K)}
  {sq : PadicAlgCl l} {io : PadicAlgCl l →+* ℂ}
  {A T : Sat ka K (PadicAlgCl l)}

structure Cuspidal (S : Finset (P ka K)) (sq : PadicAlgCl l)
    (io : PadicAlgCl l →+* ℂ) (d : ℕ) (A : Sat ka K (PadicAlgCl l)) : Prop where
  cusp : Cusp d sq (B2.sS S) A
  realized : ∃ σ : Gal K l d, WildFree S σ ∧ IsPureOffSet σ S A io

theorem CurveTheorems.estimate (h : CurveTheorems)
    (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hq : sq ^ 2 = Nat.card ka)
    (zeta : ZetaBound ka K l (B2.sS S) (C*m))
    (a : Cuspidal S sq io d A) (u : Cuspidal S sq io d T)
    (hb : 0 < b) (hm : 0 < m) (w : Point ka K (B2.sS S) b) (hw : value io A w ≠ 0)
    (eqw : value io T w = value io A w) :
    Nonempty (Estimate io (B2.sS S) sq A T (Nat.card ka) (d*d*C+b) m) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, r3, -⟩ := h.cusp
  obtain ⟨gen,K1,om,ψ,fr⟩ := exists_genusZeroFrobeniusCriterion h.differentials hK l
  obtain ⟨σ,un,pu⟩ := a.realized
  obtain ⟨τ,ut,pt⟩ := u.realized
  obtain ⟨Z,P',L,nd,dj,po⟩ := r3 ka K _ gen K1 om ψ d fr sq S _ hq pu.1 u.cusp d _ a.cusp
  obtain ⟨δ,dual⟩ := (h.tensor ka K l sq d hK hl hq σ).1
  obtain ⟨π,tensor⟩ := (h.tensor ka K l sq d hK hl hq τ).2.1 d δ
  have pure := pmul pt (isPure_dual pu dual) tensor
  obtain ⟨X,Y,e,hX,hY⟩ := (h.weight ka K l sq _ hK hl hq π S _ io pure).1
  have q0 : (0 : ℝ) < Nat.card ka := Nat.cast_pos.mpr Nat.card_pos
  have sub := LFunctionPoleBound.le L.1 (fun x m n => dj x n m)
    e.1 (zero_not_mem_of_norm_eq_pos q0 hY) fun n hn => (L.2 n hn).symm.trans (e.2 n hn)
  have nz : sq ^ 2 ≠ 0 := hq ▸ Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have card : P'.card ≤ b := poles_le ⟨L,nd,dj,po⟩ nz hb w hw eqw
  refine ⟨⟨Z,P',⟨L,nd,dj,po⟩,fun x hx =>
    Real.le_sqrt_of_sq_le (hX _ (Multiset.mem_of_le sub hx)),?_⟩⟩
  have up : WildFree S π := by
    intro p field g hg
    apply Units.ext
    rw [tensor,dual,map_inv,ut p field g hg,un p field g hg]
    simp
  have z : 0 ∉ P' := by
    intro hz
    have tw := (po 0).mp (by rwa [mul_zero])
    have fixed : value io A w = io 0 ^ b * value io A w :=
      eqw.symm.trans (value_twist tw w)
    rw [map_zero,zero_pow hb.ne',zero_mul] at fixed
    exact hw fixed
  have := Fintype.ofFinite ka
  obtain ⟨p,_,f,hp,hf⟩ := FiniteField.card' ka
  have hB : IsFunctionFieldCharPrimeToEll l p ka K :=
    ⟨hp,fun eq => hl (eq ▸ CharP.cast_eq_zero ka p),‹_›,‹_›,hK⟩
  have count := ZetaBound.degree_le h.rational h.euler hB (Nat.card_eq_fintype_card.trans hf)
    pu.1 zeta π up (fun v hv => (pure.2 v hv).1) z L
  rw [add_mul,mul_assoc (d*d)]
  exact count.trans (Nat.add_le_add le_rfl (card.trans (Nat.le_mul_of_pos_right _ hm)))

theorem CurveTheorems.cuspidal_tame (h : CurveTheorems)
    (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hq : sq ^ 2 = Nat.card ka)
    (io : PadicAlgCl l →+* ℂ) (hS : S.Nonempty) (σ : Gal K l d)
    (ir : σ.IsIrreducibleFiniteOrderDet ka) (un : CurveTame S σ.ρ) :
    ∃ A : Sat ka K (PadicAlgCl l), Cuspidal S sq io d A ∧ ∀ v ∉ S, σ.HasFrobeniusRootsAt v (A v) := by
  have lc := h.langlands ka K l sq d hK hl hq
  obtain ⟨A,cu,roots⟩ := lc.2.1 σ ir
  obtain ⟨_,_,pure⟩ := (lc.2.2.2.2 σ ir).2.1
  refine ⟨A,⟨cuspidal_mono_places cu (fun v hv =>
    not_mem_ramified_iff_unramified.mpr (un.unr v (mt mS.2 hv))),
    σ,un.wildFree,hS,fun v hv => ⟨roots v (un.unr v hv),fun x hx => ?_⟩⟩,
    fun v hv => roots v (un.unr v hv)⟩
  exact ((pure v _ (roots v (un.unr v hv))).2 x hx).1 io

theorem CurveTheorems.cuspidal (h : CurveTheorems)
    (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hq : sq ^ 2 = Nat.card ka)
    (io : PadicAlgCl l →+* ℂ) (hS : S.Nonempty) (σ : Gal K l d)
    (ir : σ.IsIrreducibleFiniteOrderDet ka) (un : ∀ v : P ka K, σ.Unr v) :
    ∃ A : Sat ka K (PadicAlgCl l), Cuspidal S sq io d A ∧ ∀ v, σ.HasFrobeniusRootsAt v (A v) := by
  have lc := h.langlands ka K l sq d hK hl hq
  obtain ⟨A,cu,roots⟩ := lc.2.1 σ ir
  obtain ⟨_,_,pure⟩ := (lc.2.2.2.2 σ ir).2.1
  have wild : WildFree S σ := by
    rintro p _ g ⟨⟨w,_,⟨v,_,hv⟩,i⟩,_⟩
    exact un v w hv.symm g i
  refine ⟨A,⟨cuspidal_mono_places cu (fun v _ => not_mem_ramified_iff_unramified.mpr (un v)),
    σ,wild,hS,fun v _ => ⟨roots v (un v),fun x hx => ?_⟩⟩,fun v => roots v (un v)⟩
  exact ((pure v _ (roots v (un v))).2 x hx).1 io

theorem CurveTheorems.conjugate (h : CurveTheorems)
    (hK : B.IsFunField ka K) (hl : (l : ka) ≠ 0) (hq : sq ^ 2 = Nat.card ka)
    (κ : ℂ ≃+* PadicAlgCl l) (s : ℂ ≃ₐ[ℚ] ℂ)
    (hS : S.Nonempty) (σ : Gal K l d)
    (ir : σ.IsIrreducibleFiniteOrderDet ka) (un : CurveTame S σ.ρ) :
    ∃ A T : Sat ka K (PadicAlgCl l), Cuspidal S sq κ.symm.toRingHom d A ∧
      Cuspidal S sq κ.symm.toRingHom d T ∧ (∀ v ∉ S, σ.HasFrobeniusRootsAt v (A v)) ∧
      ∀ {i}, ∀ x : Point ka K (B2.sS S) i, value κ.symm.toRingHom T x =
        s (value κ.symm.toRingHom A x) := by
  let e := ((κ.symm.trans s.toRingEquiv).trans κ).toRingHom
  obtain ⟨τ,t,eq,r⟩ := companion_of_LC h.langlands hK hl hl σ ir e
  have tame := h.factors.transfer_tame_rank hK hl hl κ (s.toRingEquiv.trans κ) σ τ un eq r
  obtain ⟨A,a,ha⟩ := h.cuspidal_tame hK hl hq κ.symm.toRingHom hS σ ir un
  obtain ⟨T,u,ht⟩ := h.cuspidal_tame hK hl hq κ.symm.toRingHom hS τ t tame
  refine ⟨A,T,a,u,ha,?_⟩
  intro i x
  have hv : x.v ∉ S := mt mS.2 x.mem
  obtain ⟨L,lA,lT,_⟩ := r x.v (un.unr x.v hv)
  have lc := (h.langlands ka K l sq d hK hl hq).2.2.2.2
  have ea := ((lc σ ir).1 x.v (un.unr x.v hv)).unique lA (ha x.v hv)
  have et := ((lc τ t).1 x.v ((eq x.v).mpr (un.unr x.v hv))).unique lT (ht x.v hv)
  rw [ea] at et
  rw [value,← et,← map_psm,value]
  change κ.symm (κ (s (κ.symm _))) = s (κ.symm _)
  rw [RingEquiv.symm_apply_apply]

end CatLib.Frobenius.Gln
