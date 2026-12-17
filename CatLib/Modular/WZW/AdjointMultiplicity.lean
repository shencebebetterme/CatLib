/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:42:39 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointSummands
public import CatLib.CategoryTheory.Abelian.SubquotientImageFiniteness

/-! # Multiplicity one of the adjoint translate

Every composition series of a product with the adjoint contains the
top translate exactly once. This includes nonsemisimple products. The
argument lifts a top vector through an arbitrary simple quotient and
uses injectivity of the inclusion into the product.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {t : DynkinType} {k : ℕ}

namespace Weight
variable (a b : Weight t k) (hb : b.val = t.adjointLabel)
    (hk : 1 ≤ k) (hd : 2 < t.dualCoxeter)
local notation "V" => a.integrableModule ⊗ b.integrableModule
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector
local notation "A" => a.adjointSum.secondModule hk hd
local notation "F" => TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
variable {X : t.TypeOneModules k}
include hb

private theorem lift_adjointSum (g : X ⟶ (V)) [Mono g] (p : X ⟶ (A)) [Epi p] :
    ∃ u : X.obj.obj.V, g.hom.val.hom.hom u = (z) ∧ p.hom.val.hom.hom u ≠ 0 := by
  have inj : Function.Injective g.hom.val.hom.hom :=
    (ModuleCat.mono_iff_injective ((F).map g)).mp inferInstance
  have sur : Function.Surjective p.hom.val.hom.hom :=
    (ModuleCat.epi_iff_surjective ((F).map p)).mp inferInstance
  obtain ⟨x,hx⟩ := sur (a.adjointSum.secondVector hk hd)
  have top := a.adjointSum.secondVector_highest hk hd
  let u := X.obj.p.proj a.adjointSum.degree x
  have hu : p.hom.val.hom.hom u ≠ 0 := by
    unfold u
    rw [← proj_map,hx]
    exact top.proj.symm ▸ top.ne_zero
  have d : a.degree + b.degree = a.adjointSum.degree := by
    ext i
    simp [degree,adjointSum,hb]
  obtain ⟨r,hr⟩ := a.product_top_line b (g.hom.val.hom.hom x)
  change (V).obj.p.proj (a.degree + b.degree) (g.hom.val.hom.hom x) = r • (z) at hr
  rw [d,proj_map] at hr
  have nr : r ≠ 0 := by
    intro e
    rw [e,zero_smul] at hr
    have eq : u = 0 := inj (hr.trans (map_zero _).symm)
    exact hu (by rw [eq,map_zero])
  exact ⟨r⁻¹ • u,by rw [map_smul,show g.hom.val.hom.hom u = r • (z) from hr,
    inv_smul_smul₀ nr],by rw [map_smul]; exact smul_ne_zero (inv_ne_zero nr) hu⟩

private theorem adjointSum_count_aux (s : ObjectCompositionSeries X) (g : X ⟶ (V)) [Mono g] :
    s.factors.count (SimpleClass.of (A)) = 0 ∨
      (s.factors.count (SimpleClass.of (A)) = 1 ∧
        ∃ u : X.obj.obj.V, g.hom.val.hom.hom u = (z)) := by
  induction s with
  | zero h => simp [ObjectCompositionSeries.factors]
  | snoc S ex hs prev ih =>
    have := ex.mono_f
    have := ex.epi_g
    have prev_count := ih (S.f ≫ g)
    by_cases h : SimpleClass.of S.X₃ = SimpleClass.of (A)
    · obtain ⟨e⟩ := SimpleClass.of_eq_iff.mp h
      obtain ⟨u,hu,nu⟩ := a.lift_adjointSum b hb hk hd g (S.g ≫ e.hom)
      have hz : prev.factors.count (SimpleClass.of (A)) = 0 := by
        rcases prev_count with eq|⟨_,v,hv⟩
        · exact eq
        have inj : Function.Injective g.hom.val.hom.hom :=
          (ModuleCat.mono_iff_injective ((F).map g)).mp inferInstance
        have eq : S.f.hom.val.hom.hom v = u := inj (hv.trans hu.symm)
        apply False.elim
        apply nu
        rw [← eq]
        exact congrArg (fun f : S.X₁ ⟶ (A) => f.hom.val.hom.hom v)
          (show S.f ≫ (S.g ≫ e.hom) = 0 by rw [← Category.assoc,S.zero,zero_comp])
      exact Or.inr ⟨by simp [ObjectCompositionSeries.factors,h,hz],u,hu⟩
    · rcases prev_count with eq|⟨eq,v,hv⟩
      · exact Or.inl (by simp [ObjectCompositionSeries.factors,Ne.symm h,eq])
      · exact Or.inr ⟨by simp [ObjectCompositionSeries.factors,Ne.symm h,eq],
          S.f.hom.val.hom.hom v,hv⟩

theorem adjointSum_count (s : ObjectCompositionSeries (V)) :
    s.factors.count (SimpleClass.of (A)) = 1 := by
  have top : GradedHighest a.adjointSum.val (V).obj (z) := by
    change GradedHighest (a.val + t.adjointLabel) _ _
    rw [← hb]
    exact a.alcoveVector_highest.tensor b.alcoveVector_highest
  have mem := s.mem_factors_of_subquotient ℂ (a.adjointSum.second_subquotient_of_highest hk hd top)
  exact ((a.adjointSum_count_aux b hb hk hd s (𝟙 _)).resolve_left
    (Nat.ne_of_gt (Multiset.count_pos.mpr mem))).1

end Weight

namespace TypeE8

theorem adjoint_multiplicity (hk : 2 ≤ k) (a : Weight E₈ k)
    (s : ObjectCompositionSeries (a.integrableModule ⊗ (adjoint hk).integrableModule)) :
    s.factors.count (@SimpleClass.of (E₈.TypeOneModules k) _ _ _
      (a.adjointSum.simple_second (le_trans (by decide) hk) dualCoxeter_gt_two)) = 1 :=
  a.adjointSum_count (adjoint hk) rfl (le_trans (by decide) hk) dualCoxeter_gt_two s

end TypeE8
end CatLib.WZW
