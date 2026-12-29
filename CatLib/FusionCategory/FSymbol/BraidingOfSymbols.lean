/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:36:42 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.BraidingExt
public import CatLib.FusionCategory.Matrix.Braiding

/-! # Realizing exchange coefficients on a fixed tensor category

The matrix construction implements the two scalar hexagons. Pulling it
back along the transfer functor reproduces every prescribed exchange
coefficient in the original trivalent basis, including those between
different objects. This gives uniqueness on the fixed category. -/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory Limits Decomp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {k S : Type*} [CommRing k] [Nontrivial k] [Fintype S] [DecidableEq S]
    {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)]
    {C : Type*} [Category* C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {P : Realization k C N}

omit [DecidableEq S] [∀ s t u, Decidable (N s t u)] in
theorem Generates.idx_nonempty (p : P.Generates) (a : S) : Nonempty (p.idx (P.X a) a) := by
  classical
  by_contra! e
  let d := p.decomp (P.X a)
  have z : (𝟙 (P.X a)) = 0 := by
    rw [← d.sum_π_ι]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : a = s
    · subst s
      exact isEmptyElim i
    rw [P.hom_eq_zero _ _ h (d.π s i),zero_comp]
  exact one_ne_zero ((P.coeff_id a).symm.trans ((congrArg _ z).trans (P.coeff_zero a)))

variable [MonoidalPreadditive C] (P)

section Transfer
variable {D : Type*} [Category* D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [HasFiniteBiproducts D] [BraidedCategory C] [BraidedCategory D]
    (Q : Realization k D N) (p : P.Generates)

/-- Converse to the transfer functor's braiding identity. Reading a
matching matrix entry gives the coefficient on the chosen simple labels. -/
theorem crossings_of_transfer (hn : ∀ a b c, N a b c → N b a c)
    (h : ∀ Y Z, (transferFunctorμ P Q p Y Z).hom ≫ (transferFunctor P Q p).map (β_ Y Z).hom =
      (β_ ((transferFunctor P Q p).obj Y) ((transferFunctor P Q p).obj Z)).hom ≫
        (transferFunctorμ P Q p Z Y).hom) :
    P.rSymbol = Q.rSymbol := by
  have rel (Y Z : C) : Rel ((p.decomp Y).tensor (p.decomp Z)) ((p.decomp Z).tensor (p.decomp Y))
      ((Q.sumDecomp (p.idx Y)).tensor (Q.sumDecomp (p.idx Z)))
      ((Q.sumDecomp (p.idx Z)).tensor (Q.sumDecomp (p.idx Y)))
      (β_ Y Z).hom (β_ (Q.sumObj (p.idx Y)) (Q.sumObj (p.idx Z))).hom := by
    have r : Rel (p.decomp (Z ⊗ Y)) ((p.decomp Z).tensor (p.decomp Y))
        (Q.sumDecomp (p.idx (Z ⊗ Y))) ((Q.sumDecomp (p.idx Z)).tensor (Q.sumDecomp (p.idx Y)))
        (𝟙 _) (transferFunctorμ P Q p Z Y).inv := rel_transfer _ _ _ _ _
    have u := ((rel_transferFunctorμ P Q p Y Z).comp
      (rel_transferFunctor_map P Q p (β_ Y Z).hom)).comp r
    simp only [h,Category.assoc,Iso.hom_inv_id,Category.comp_id,Category.id_comp] at u
    exact u
  funext a b c
  by_cases ok : N a b c
  · obtain ⟨i⟩ := p.idx_nonempty a
    obtain ⟨j⟩ := p.idx_nonempty b
    have e := rel (P.X a) (P.X b) c ⟨⟨(a,b),ok⟩,i,j⟩ ⟨⟨(b,a),hn _ _ _ ok⟩,j,i⟩
    rw [entry_braiding,entry_braiding] at e
    simp only [Decomp.ι_π,tensorHom_id,id_whiskerRight,Category.id_comp] at e
    exact e
  rw [P.rSymbol_eq_zero ok,Q.rSymbol_eq_zero ok]

end Transfer

variable [MonoidalLinear k C]

/-- A generating unital trivalent basis realizes each supported system
of R-symbols satisfying both hexagons by exactly one braiding. -/
theorem existsUnique_braiding {e : S} {ε : 𝟙_ C ≅ P.X e} (u : P.IsUnital e ε)
    (p : P.Generates) (hn : ∀ a b c, N a b c → N b a c)
    {R R' : S → S → S → k} (hi : IsInverseBraiding N R R')
    (h : HexagonForward P.fSymbol R) (h' : HexagonForward P.fSymbol R')
    (hz : ∀ a b c, ¬N a b c → R a b c = 0) :
    ∃! b : BraidedCategory C, P.crossings b = R := by
  have coh : FusionMat.Coherent N P.fSymbol P.fSymbolInv e :=
    ⟨P.fSymbol_supported,P.fSymbol_pentagon,P.fSymbol_isInverse,P.fSymbol_normalized u,
      u.fusion_left,u.fusion_right⟩
  let := FusionMat.monoidalCategory _ _ _ _ coh
  let := FusionMat.monoidalPreadditiveB _ _ _ _ coh
  let := FusionMat.monoidalLinear _ _ _ _ coh
  let : HasFiniteBiproducts (FusionMat.Obj k S) := FusionMat.hasFiniteBiproducts
  let := FusionMat.braidedCategory coh hn hi h h'
  let Q := FusionMat.realization coh
  have eq : Q.rSymbol = R := by
    funext a b c
    by_cases ok : N a b c
    · have w : Q.v a b c ≫ (β_ _ _).hom = R a b c • Q.v b a c :=
        FusionMat.vec_braidHom (k:=k) hn R a b c
      rw [rSymbol,← Category.assoc,w,Linear.smul_comp,Q.v_w _ _ _ (hn a b c ok),
        Q.coeff_smul,Q.coeff_id,mul_one]
    rw [Q.rSymbol_eq_zero ok,hz _ _ _ ok]
  let := (transferFunctorCoreMonoidal P Q p (FusionMat.realization_fSymbol coh).symm u
    (FusionMat.realization_isUnital coh)).toMonoidal
  let b := BraidedCategory.ofFullyFaithful (transferFunctor P Q p)
  let br : (transferFunctor P Q p).Braided := {
    braided _ _ := by simp +instances [b,BraidedCategory.ofFullyFaithful,BraidedCategory.ofFaithful] }
  have r : P.crossings b = R :=
    (P.crossings_of_transfer Q p hn (fun Y Z => br.braided Y Z)).trans eq
  exact ⟨b,r,fun b' e' => P.crossings_injective p (e'.trans r.symm)⟩

end FSymbol.Realization
