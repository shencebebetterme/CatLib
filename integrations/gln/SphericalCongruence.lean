/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 12:42:51 +08:00
-/
import integrations.gln.SchurReduction

/-! # Independence of spherical values from the lifts at a finite depth

Only the characteristic polynomials away from the omitted places have
to agree. Equality of reduced multisets of roots is unnecessary.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open Function Set PadicSections PadicSections.G PadicSections.G.PurityGeneralLinear
open HE HR FunctionFieldLanglands ProductFormulaTraceTheory KroneckerEigenvalues
open External.Companion Module FrobeniusOnCocyclesPart06
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open B2 ConstantExtensionBaseChange Cv.WhittakerUnfolding FunctionFieldLFunctionRoots
open Deformation
namespace Modular
variable {k K E : Type} [Field k] [Field K] [Algebra k K] [Field E] {n : ℕ}
    {N : B.HDiv k K} {φ : Fam k K n → E} {ℓ : ℕ} [Fact ℓ.Prime]

open Cv Cv.Approximation₂ Cv.CentralCharacter₂
variable {s : Specialization (PadicAlgCl ℓ) (SeriesClosure ℓ)}
  {F : AdditiveCharacterFrame k K (PadicAlgCl ℓ)} {r : ℕ}
  {w w' : Sat k K (PadicAlgCl ℓ)} {Wh Wh' : Fam k K (r+2) → PadicAlgCl ℓ}

theorem spherical_congruent (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (hw' : HasRankAndHeckeDeterminant F (r+2) w') (h' : Sph F w' Wh')
    (D : LaurentData s.order F w) (D' : LaurentData s.order F w')
    (pol : ∀ x ∉ F.T, s.factors n (w x) = s.factors n (w' x))
    (g) (hg : IsAdelicFamily g) : s.atDepth n (Wh g) = s.atDepth n (Wh' g) := by
  let z (x : P k K) (i : Fin (r+2)) : ℤ := i.val * F.D x
  let b : Fam k K (r+2) := fun x => Lo.pw (F.pi x) (z x)
  have hb : IsAdelicFamily b := isAdelicFamily_tp_of_units F.pi
    (fun i : Fin (r+2) => ((i : ℕ) : ℤ) • F.D)
  have w1 : Wh b = 1 := h.2.2.2.2
  have claim (S : Finset (P k K)) (g : Fam k K (r+2)) (hg : IsAdelicFamily g)
      (H : ∀ x ∉ S, (b x)⁻¹ * g x ∈ Kx _ x) : s.atDepth n (Wh g) = s.atDepth n (Wh' g) := by
    induction S using Finset.induction_on generalizing g with
    | empty =>
      have e := h.2.2.1 b (b⁻¹*g) hb
        (KN_zero_iff_forall_mem_Kx.mpr fun x => H x (by simp))
      rw [mul_inv_cancel_left,w1] at e
      have e' := h'.2.2.1 b (b⁻¹*g) hb
        (KN_zero_iff_forall_mem_Kx.mpr fun x => H x (by simp))
      rw [mul_inv_cancel_left,show Wh' b = 1 from h'.2.2.2.2] at e'
      rw [e,e']
    | @insert x S _ ih =>
      let g' : Fam k K (r+2) := Function.update g x (b x)
      have m : IsAdelicFamily g' := (hg.insert x).subset fun y a => by
        by_cases e : y = x
        · exact .inl e
        · exact .inr (fun l => a (by simpa [g',e] using l))
      have ig := ih g' m fun y hy => by
        by_cases e : y = x
        · simp [g',e]
        · simpa [g',e] using H y (by simp [e,hy])
      by_cases t : x ∈ F.T
      · have off : ∀ y ∉ F.T, g y = g' y := fun y hy => by
          simp [g',(ne_of_mem_of_not_mem t hy).symm]
        rw [sph_congr h off,sph_congr h' off]
        exact ig
      obtain ⟨_,ψ,fr,_⟩ := frame hF (kG1 purityMain_kf) x
      obtain ⟨u,a,v,hv,hu,e⟩ := (localAlgebraFacts_holds.1 K x.1 (F.pi x) (PadicAlgCl ℓ) ψ (r+2) fr (g x)).1
      let c := a - z x
      have eq : g = Pi.mulSingle x u * (g' * Pi.mulSingle x (Lo.pw (F.pi x) c)) *
          Pi.mulSingle x v := by
        funext y
        by_cases d : y = x
        · subst y
          simp only [Pi.mul_apply,Pi.mulSingle_eq_same,g',Function.update_self,b,
            ← uniformizerDiagonal_add,c,show z x + (a - z x) = a by abel]
          exact e
        · simp [g',d]
      obtain ⟨σ,hs,is⟩ := schur_mem (weightsAdmissible hw t).1
        (weightsAdmissible hw t).2 (D.2.2.2 x t).1 (D.2.2.2 x t).2
      obtain ⟨σ',hs',is'⟩ := schur_mem (weightsAdmissible hw' t).1
        (weightsAdmissible hw' t).2 (D'.2.2.2 x t).1 (D'.2.2.2 x t).2
      have red := s.schur n hs is (D.2.2.2 x t).1 (weightsAdmissible hw t).1
        (weightsAdmissible hw t).2 (D.2.2.2 x t).2
      have red' := s.schur n hs' is' (D'.2.2.2 x t).1 (weightsAdmissible hw' t).1
        (weightsAdmissible hw' t).2 (D'.2.2.2 x t).2
      rw [pol x t,← red'] at red
      have same : s.atDepth n (σ c) = s.atDepth n (σ' c) := congrFun red c
      have t₁ := ad_mul m (ad_single x (Lo.pw (F.pi x) c))
      rw [eq,sph_rk h x _ (ad_mul (ad_single x u) t₁) v hv,
        spherical_mulSingle_unipotent_mul h t u _ hu t₁,
        sph_sh purityMain_kf localAlgebraFacts_holds hF hw h t hs m
          (c := 0) (by simp [g',b,z]) c,
        sph_rk h' x _ (ad_mul (ad_single x u) t₁) v hv,
        spherical_mulSingle_unipotent_mul h' t u _ hu t₁,
        sph_sh purityMain_kf localAlgebraFacts_holds hF hw' h' t hs' m
          (c := 0) (by simp [g',b,z]) c]
      have base := s.order.pow_mem D.2.1 x.deg
      have sq (l : ℤ) := zpower_mem base (by rw [← inv_pow];exact s.order.pow_mem D.2.2.1 _) l
      have i := D.spherical hF hw h g' m
      have i' := D'.spherical hF hw' h' g' m
      have ps : F.ps x (Lo.sd u) ∈ s.order := D.1 _
      rw [s.atDepth_mul n ps (s.order.mul_mem (s.order.mul_mem (sq _) (is c)) i),
        s.atDepth_mul n ps (s.order.mul_mem (s.order.mul_mem (sq _) (is' c)) i'),
        s.atDepth_mul n (s.order.mul_mem (sq _) (is c)) i,
        s.atDepth_mul n (s.order.mul_mem (sq _) (is' c)) i',
        s.atDepth_mul n (sq _) (is c),s.atDepth_mul n (sq _) (is' c),same,ig]
  exact claim (hg.union hb).toFinset g hg fun x hx =>
    mul_mem (inv_mem (by_contra fun w => hx ((hg.union hb).mem_toFinset.mpr (.inr w))))
      (by_contra fun w => hx ((hg.union hb).mem_toFinset.mpr (.inl w)))

open PoincareSeriesEigenforms Matrix

theorem coset_congruent (hF : F.IsAdmissibleAdditiveCharacterFrame)
    (hw : HasRankAndHeckeDeterminant F (r+2) w) (h : Sph F w Wh)
    (hw' : HasRankAndHeckeDeterminant F (r+2) w') (h' : Sph F w' Wh')
    (D : LaurentData s.order F w) (D' : LaurentData s.order F w')
    (pol : ∀ x ∉ F.T, s.factors n (w x) = s.factors n (w' x))
    {t : Fam k K (r+1)} {κ : Fam k K (r+1) → PadicAlgCl ℓ}
    (hk : Kap F t κ) (kt : κ t ∈ s.order)
    {a : GL (Fin (r+2)) K} (ha : a = 1 ∨ a = cy (r+2) K)
    {g : Fam k K (r+2)} {y : Fam k K (r+1)} (hg : IsAdelicFamily g) (hy : IsAdelicFamily y) :
    s.congruent n (WhittakerCosetSum a Wh κ g y) (WhittakerCosetSum a Wh' κ g y) := by
  have ik (b) : κ b ∈ s.order := by
    by_cases z : κ b = 0
    · rw [z]; exact s.order.zero_mem
    obtain ⟨m,u,hm,l,v,d⟩ := hk.2.2.2.2 b z
    rw [hk.1 b,d,← hk.1,hk.2.2.2.1 _ _ l v,hk.2.1 _ _ hm]
    exact s.order.mul_mem (D.1 _) (s.order.mul_mem (D.1 _) kt)
  let I := GL (Fin (r+1)) K ⧸ UpperUnitriangularSubgroup₂ (r+1) K
  let b := fun c : I => cst (Quotient.out c)⁻¹ * y
  let f := fun W (c : I) => PoincareSeriesTerm a W κ g (b c)
  have fin : (Function.support (f Wh)).Finite := pt_fin purityMain_kf localAlgebraFacts_holds hF h hk ha hg hy
  have fin' : (Function.support (f Wh')).Finite := pt_fin purityMain_kf localAlgebraFacts_holds hF h' hk ha hg hy
  let U := (fin.union fin').toFinset
  have ad (c : I) := pt_ad purityMain_kf localAlgebraFacts_holds hF a hg
    (show IsAdelicFamily (b c) from ad_mul ((enf purityMain_kf localAlgebraFacts_holds hF).cst _) hy)
  have i (c : I) : f Wh c ∈ s.order :=
    s.order.mul_mem (D.spherical hF hw h _ (ad c)) (ik _)
  have i' (c : I) : f Wh' c ∈ s.order :=
    s.order.mul_mem (D'.spherical hF hw' h' _ (ad c)) (ik _)
  change s.congruent n (∑ᶠ c, f Wh c) (∑ᶠ c, f Wh' c)
  rw [finsum_eq_sum_of_support_subset _ (s := U) (fun _ e => (fin.union fin').mem_toFinset.mpr (.inl e)),
    finsum_eq_sum_of_support_subset _ (s := U) (fun _ e => (fin.union fin').mem_toFinset.mpr (.inr e))]
  have l : (∑ c ∈ U, f Wh c) ∈ s.order := s.order.sum_mem (fun c _ => i c)
  have l' : (∑ c ∈ U, f Wh' c) ∈ s.order := s.order.sum_mem (fun c _ => i' c)
  refine ⟨l,l',?_⟩
  rw [← s.atDepth_apply n l,← s.atDepth_apply n l',s.atDepth_sum n U (fun c _ => i c),
    s.atDepth_sum n U (fun c _ => i' c)]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold f PoincareSeriesTerm
  rw [s.atDepth_mul n (D.spherical hF hw h _ (ad c)) (ik _),
    s.atDepth_mul n (D'.spherical hF hw' h' _ (ad c)) (ik _),
    spherical_congruent hF hw h hw' h' D D' pol _ (ad c)]

end Modular

open Lean in
run_cmd do
  for name in [``Modular.spherical_congruent, ``Modular.coset_congruent] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
