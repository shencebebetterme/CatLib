/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 13:49:38 +08:00
-/
import integrations.gln.CommonTranslate

/-! # Uniform expansion of point evaluations

A single finite linear combination works for the two evaluations
simultaneously and across the entire family of upper parameters.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Modular.Spectral
open Classical Matrix PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open FunctionFieldLanglands Cv B2 Cv.WhittakerUnfolding HeckeRootBoundMain ConverseTheoremTwists
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {ka K Om I : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
    {F : AdditiveCharacterFrame ka K Om} {x : P ka K} {w : I → Sat ka K Om}
    {Wh : I → Fam ka K (k+2) → Om}
    {t t' : Fam ka K (k+1)} {κ κ' : Fam ka K (k+1) → Om}

def expansions (F : AdditiveCharacterFrame ka K Om) (x : P ka K)
    (k : ℕ) (w : I → Sat ka K Om) (b : Bool) (d : ℤ) :
    Submodule Om ((I → Om) × (I → Om)) :=
  Submodule.span Om {z | ∃ (A : Sat ka K Om) (φ : ResidueVectorForm Om x k) (c : Om),
    IsLowerResidueVectorForm F x A 1 φ ∧ ∀ i,
      Equations F x (w i) ((-1)^k) (tp F.pi (a0 F k)) (hd (a0 F k) (k+1))
        c A 1 (adjust b φ) d (z.1 i) (z.2 i)}

theorem expansion_mem [CharZero Om] (hF : F.IsAdmissibleAdditiveCharacterFrame) (ι : Om ≃+* ℂ)
    (hx : x ∉ F.T) (hw : ∀ i, HasRankAndHeckeDeterminant F (k+2) (w i))
    (h : ∀ i, Sph F (w i) (Wh i)) (hk : Kap F t κ) (hk' : Kap F t' κ')
    {c : Om} (ex : ∀ i, Expanded F x (w i) (Wh i) ((-1)^k) (tp F.pi (a0 F k))
      κ κ' (hd (a0 F k) (k+1)) c)
    (ξ : Fin (k+1) → x.1) (y : Fam ka K (k+1)) (hy : IsAdelicFamily y) :
    ∃ b, ((fun i => WhittakerCosetSum 1 (Wh i) κ (gx F x ξ) y),
      (fun i => WhittakerCosetSum (cy (k+2) K) (Wh i) κ' (gx F x ξ) y)) ∈
        expansions F x k w b (dg y) := by
  obtain ⟨b,φ,z,q⟩ := sample_pairing hF ι hx ξ y hy
  refine ⟨b,?_⟩
  have := hF.1.1
  have := fin_res purityMain_kf hF x
  let _ := Fintype.ofFinite (Lo.κ x.1)
  let hK := hF.1.2.1
  let L := integrate hK F x k (dg y)
  let U : I → space F x k := fun i => ⟨_,column_admissible hF
    (sum_invariances hF ι (hw i) (h i) hk (.inl rfl)) hx b⟩
  let V : I → space F x k := fun i => ⟨_,column_admissible hF
    (sum_invariances hF ι (hw i) (h i) hk' (.inr rfl)) hx b⟩
  let P : ResidueVectorForm Om x k →ₗ[Om] ((I → Om) × (I → Om)) :=
    (LinearMap.pi fun i => (LinearMap.applyₗ (U i)).comp L).prod
      (LinearMap.pi fun i => (LinearMap.applyₗ (V i)).comp L)
  have eq (f : ResidueVectorForm Om x k) : P f = ((fun i => pairing F x (dg y) f (U i).val),
      (fun i => pairing F x (dg y) f (V i).val)) :=
    Prod.ext (funext fun i => functional_apply hK _ f (U i))
      (funext fun i => functional_apply hK _ f (V i))
  have mem : tests F x k ≤ (expansions F x k w b (dg y)).comap P := by
    apply Submodule.span_le.mpr
    rintro f ⟨A,hf⟩
    change P f ∈ expansions F x k w b (dg y)
    rw [eq]
    apply Submodule.subset_span
    refine ⟨A,f,c,hf,fun i => ?_⟩
    obtain ⟨dat,m⟩ := adjusted hF hx hf b
    change Equations _ _ _ _ _ _ _ _ _ _ _
      (pairing F x (dg y) f (residueColumn F x b (WhittakerCosetSum 1 (Wh i) κ)))
      (pairing F x (dg y) f (residueColumn F x b (WhittakerCosetSum (cy (k+2) K) (Wh i) κ')))
    rw [adjusted_pairing hF hf,adjusted_pairing hF hf]
    exact ex i A 1 _ _ dat m
  have a : P φ ∈ expansions F x k w b (dg y) := mem (z ⊤).1
  rw [eq] at a
  rw [funext fun i => q _ _ _ _ _ (hw i) (h i) hk (.inl rfl),
      funext fun i => q _ _ _ _ _ (hw i) (h i) hk' (.inr rfl)]
  exact a

theorem uniform_expansion [CharZero Om] (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (ι : Om ≃+* ℂ) (hw : ∀ i, HasRankAndHeckeDeterminant F (k+2) (w i))
    (h : ∀ i, Sph F (w i) (Wh i))
    (dt : ∀ i j, ∀ V ∉ F.T, (w i V).prod = (w j V).prod) (j : I) :
    ∃ (t t' : Fam ka K (k+1)) (κ κ' : Fam ka K (k+1) → Om),
      Kap F t κ ∧ κ t = 1 ∧ Kap F t' κ' ∧ κ' t' = oU (Wh j) (tp F.pi (a0 F k)) ∧
      ∀ x ∉ F.T, F.D x = 0 → ∀ ξ (y : Fam ka K (k+1)), IsAdelicFamily y →
        ∃ b, ((fun i => WhittakerCosetSum 1 (Wh i) κ (gx F x ξ) y),
          (fun i => WhittakerCosetSum (cy (k+2) K) (Wh i) κ' (gx F x ξ) y)) ∈
            expansions F x k w b (dg y) := by
  obtain ⟨τ,κ,hk,e,trans,z⟩ := series_unfolding ka K Om F k hF ⟨ι⟩ ((-1)^k)
  have nz := oU_tp_a0_ne_zero purityMain_kf matrix_identities_hold hF (hw j) (h j)
  refine ⟨_,_,_,_,hk,e,trans _ nz,?_,fun x hx hD ξ y hy => ?_⟩
  · rw [mul_inv_cancel_right,e,mul_one]
  obtain ⟨a,_,u⟩ := z x hx hD
  refine expansion_mem hF ι hx hw h hk (trans _ nz)
    (c := a * oU (Wh j) (tp F.pi (a0 F k))) (fun i => ?_) ξ y hy
  rw [common_translate hF hw h dt j i]
  exact u _ _ (hw i) (h i)

open Lean in
run_cmd do
  let axioms ← collectAxioms ``uniform_expansion
  for ax in axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "uniform_expansion depends on {ax}"
  logInfo m!"uniform_expansion uses only {axioms}"

end CatLib.Frobenius.Gln.Modular.Spectral
