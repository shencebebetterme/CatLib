/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:42:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TannakianSocle
public import CatLib.FusionCategory.Grading.PerfectTower
public import CatLib.FusionCategory.Grading.WeakSubquotients

/-! # The integral weakly anisotropic core of a weakly group-theoretical category -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable {k : Type u} {C : Type (u+1)} [Field k] [IsAlgClosed k] [CategoryTheory.Category.{u} C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

set_option quotPrecheck false
local notation "P" => invertibles k C
local notation "R" => (invertibles k C).centralizer
local notation "E" => invertibles k C ⊓ (invertibles k C).centralizer

attribute [local instance] finiteSub
variable [CharZero k]
set_option maxHeartbeats 720000

omit [CharZero k] in
theorem socle_ne {S T : Sub} (le : T ≤ S) (t : T.Tannakian) (ne : T ≠ ⊥) :
    S.socle ≠ ⊥ := by
  obtain ⟨U,_,m⟩ := exists_minimal_le_of_wellFoundedLT
    (fun X : Sub => X ≤ S ∧ X.Tannakian ∧ X ≠ ⊥) T ⟨le,t,ne⟩
  have u : U ≤ S.socle := le_sSup (show U ∈ {V | S.MinimalEven V} from m)
  exact fun h => m.1.2.2 (le_bot_iff.mp (h ▸ u))

theorem tannakian_in_minimal (int : IsIntegralFusion (C := C) k)
    (weak : IsWeaklyGroupTheoreticalFusion k C)
    (small : (E).fpDim ≤ 2) (np : ¬ (R) ≤ P) : (R).socle ≠ ⊥ := by
  obtain ⟨J,le,m⟩ := exists_minimal_le_of_wellFoundedLT (fun T : Sub => ¬ T ≤ P) (R) np
  have sm (T : Sub) (lt : T < J) : T.fpDim < 4 := by
    have pt : T ≤ P := Classical.byContradiction fun h => lt.not_ge (m.2 h lt.le)
    have a := strictMono_fpDim.monotone (le_inf pt (lt.le.trans le))
    exact (a.trans small).trans_lt (by norm_num)
  have big : 1 < J.fpDim :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) ((J.four_le_adjoint int m.1).trans
      (strictMono_fpDim.monotone J.adjoint_le_self))
  let := BraidedFusionCategory.ofExisting k J.Category
  obtain ⟨A,c,s,t,gt,⟨j⟩⟩ := PerfectFusion.tannakian (weak.subcategory J)
    (J.perfect_of_small_proper int m.1 sm) big
  let := SimpleClass.fintype k J.Category
  let := SimpleClass.fintype k A
  let T := FusionImage.classes k j.F j.ff
  have a : T.Tannakian := tannakian_image j t
  apply socle_ne ((J.inside_self T).trans le) (J.inside_tannakian T a)
  intro eq
  have e := J.inside_fpDim T
  rw [eq,bottom_eq_trivial,fpDim_trivial,show T.fpDim = _ from FusionImage.fpDim k j.F j.ff] at e
  exact gt.ne e

/-- For integral weakly group-theoretical categories, failure of
pointedness yields a characteristic nontrivial Tannakian subcategory.
No nondegeneracy assumption is required. -/
theorem characteristic_tannakian (int : IsIntegralFusion (C := C) k)
    (weak : IsWeaklyGroupTheoreticalFusion k C) (np : ¬ IsPointedTensorCategory (C := C)) :
    ∃ T : Sub, T.Characteristic ∧ T.Tannakian ∧ T ≠ ⊥ := by
  have p := characteristic_invertibles (C := C) (k := k)
  by_cases no : ∀ T : Sub, T ≤ (E) → T.Tannakian → T = ⊥
  · have sm := radical_bound no
    have n : ¬ (R) ≤ P := by
      intro h
      have bound := strictMono_fpDim.monotone (le_inf h (le_refl (R)))
      have npt : ¬ (⊤ : Sub) ≤ P := by
        intro all
        apply np
        intro X sx
        exact (show IsTensorInvertible (SimpleClass.of X).rep from
          all (show (⊤ : Sub).mem (SimpleClass.of X) from True.intro)).of_iso (SimpleClass.repOfIso X)
      have b := (⊤ : Sub).four_le_adjoint int npt
      have d := b.trans ((strictMono_fpDim.monotone adjoint_le_pointed_centralizer).trans
        (bound.trans sm))
      norm_num at d
    refine ⟨(R).socle,p.centralizer.socle,socle_tannakian _ ?_,tannakian_in_minimal int weak sm n⟩
    intro T U t u
    by_cases eq : T = U
    · subst U
      exact t.1.2.1.1
    have dis := t.disjoint u eq
    rw [bottom_eq_trivial] at dis
    rw [← minimal_even_adjoint int no u]
    apply disjoint_adjoint
    intro i a b
    exact (show (trivial k).mem i from dis ▸ (show (T ⊓ U).mem i from ⟨a,b⟩))
  · push Not at no
    obtain ⟨T,h,t,ne⟩ := no
    refine ⟨(E).socle,(p.inf p.centralizer).socle,socle_tannakian _ ?_,socle_ne h t ne⟩
    intro A B a b
    exact a.1.1.trans (pointed_radical_symmetric.trans (centralizer_antitone b.1.1))

end CatLib.ClosedSimpleClasses
