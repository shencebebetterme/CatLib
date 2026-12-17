/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:47:18 +08:00
-/
module

public import CatLib.Modular.WZW.LevelBound
public import CatLib.Modular.WZW.AlcoveRepresentation

/-! # Splitting a self-extension of an alcove simple

Lift the highest vector in its own degree. Its cyclic span cannot meet
the given submodule nontrivially, since the latter would then contribute
a second highest line in a cyclic highest module.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory Limits QuantumGroup.Lusztig DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

section
variable {t : DynkinType} {k ℓ : ℕ} (a : Weight t ℓ)
local notation "F" => TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
variable (fac : ∀ j, QuantumGroup.quantumFactorial ((t.quantumDatum k).param j) (a.val j) ≠ 0)
  {A : t.TypeOneModules k} [Simple A.obj] {v : A.obj.obj.V} (hv : GradedHighest a.val A.obj v)
variable {X : t.TypeOneModules k} {i : A ⟶ X} {p : X ⟶ A} {w : i ≫ p = 0}
  (h : (ShortComplex.mk i p w).ShortExact)
include fac hv h

private theorem lift_top :
    ∃ x : X.obj.obj.V, GradedHighest a.val X.obj x ∧ p.hom.val.hom.hom x = v := by
  have hs : Function.Surjective p.hom.val.hom.hom := (h.map_of_exact (F)).moduleCat_surjective_g
  obtain ⟨y,hy⟩ := hs v
  let x := X.obj.p.proj a.degree y
  have e : p.hom.val.hom.hom x = v := by
    rw [show x = X.obj.p.proj a.degree y by rfl, ← proj_map, hy]
    exact hv.proj
  have hx : X.obj.p.proj a.degree x = x := by
    have g := X.obj.p.projectors.apply_of_mem (b := a.degree) (x := x) ⟨y,rfl⟩ a.degree
    rw [ite_eq_left rfl] at g
    exact g
  have hn : x ≠ 0 := fun hz => hv.ne_zero (by rw [← e, hz, map_zero])
  refine ⟨x, highest_of_degree X a hx hn ?_, e⟩
  have hb (j : A.obj.Index) : t.height (A.obj.p.degree j) ≤ t.height a.degree := by
    by_contra! lt
    have hj : A.obj.p.proj (A.obj.p.degree j) (A.obj.p.basis j) =
        A.obj.p.basis j := by simp
    exact lt.ne (congrArg t.height (a.eq_of_height_ge_of_factorial fac hv hj
      (A.obj.p.basis.ne_zero j) lt.le))
  intro l
  rcases degree_of_shortExact h l with ⟨j,hj⟩ | ⟨j,hj⟩ <;>
    exact (congrArg t.height hj.symm).le.trans (hb j)

private theorem disjoint_top {x : X.obj.obj.V} (hx : GradedHighest a.val X.obj x)
    (hp : p.hom.val.hom.hom x = v) (r : t.restricted k)
    (hr : p.hom.val.hom.hom (X.obj.obj.ρ r x) = 0) : X.obj.obj.ρ r x = 0 := by
  have he := h.map_of_exact (F)
  have ex : Function.Exact i.hom.val.hom.hom p.hom.val.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he.exact
  obtain ⟨y,hy⟩ := (ex _).mp hr
  by_cases hn : y = 0
  · rw [← hy, hn, map_zero]
  obtain ⟨u,hu⟩ := WeightModule.HasIntegralWeights.cyclic A.property y hn v
  have htop : i.hom.val.hom.hom v = X.obj.obj.ρ (u*r) x := by
    change A.obj.obj.ρ u y = v at hu
    rw [← hu, i.hom.val.comm, hy, map_mul, Module.End.mul_apply]
  obtain ⟨c,hc⟩ := a.exists_topCoefficient_of_factorial fac (u*r)
  have eq : i.hom.val.hom.hom v = c • x := by
    have e := hc X.obj x hx
    rw [← htop, proj_map, show A.obj.p.proj a.degree v = v from hv.proj] at e
    exact e
  have hzero := (ex _).mpr ⟨v,eq⟩
  rw [map_smul, hp] at hzero
  have hz := (smul_eq_zero.mp hzero).resolve_right hv.ne_zero
  rw [hz, zero_smul] at eq
  have hi : Function.Injective i.hom.val.hom.hom := he.moduleCat_injective_f
  exact (hv.ne_zero (hi (eq.trans (map_zero _).symm))).elim

/-- Every self-extension of a finite alcove simple in the type-one category splits. -/
theorem selfExtension_split_of_factorial : IsSplitEpi p := by
  obtain ⟨x,hx,hp⟩ := a.lift_top fac hv h
  let S := X.obj.orbit hx.proj
  let Y : t.TypeOneModules k :=
    ⟨S.toWeightModule, WeightModule.HasIntegralWeights.of_mono X.property S.inclusion⟩
  let j : Y ⟶ X := (typeOne (t.quantumDatum k)).homMk S.inclusion
  have inj : Function.Injective (j ≫ p).hom.val.hom.hom := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    obtain ⟨r,hr⟩ := (show S.space from y).property
    change X.obj.obj.ρ r x = (show S.space from y).val at hr
    change p.hom.val.hom.hom (show S.space from y).val = 0 at hy
    apply Subtype.ext
    rw [← hr] at hy
    exact hr.symm.trans (a.disjoint_top fac hv h hx hp r hy)
  have hm : Mono ((F).map (j ≫ p)) := (ModuleCat.mono_iff_injective _).mpr inj
  let : (F).ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
  have := (F).mono_of_mono_map hm
  have ne : j ≫ p ≠ 0 := by
    let z : Y.obj.obj.V := (⟨x, 1, by simp⟩ : S.space)
    intro hz
    exact hv.ne_zero (hp.symm.trans
      (congrArg (fun f : Y ⟶ A => f.hom.val.hom.hom z) hz))
  have : Simple ((typeOne (t.quantumDatum k)).ι.obj A) := inferInstanceAs (Simple A.obj)
  have : Simple A := (typeOne (t.quantumDatum k)).ι.simple_of_simple_obj A
  have := isIso_of_mono_of_nonzero ne
  exact ⟨⟨⟨inv (j ≫ p) ≫ j, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩

end

variable {t : DynkinType} {k : ℕ} (a : Weight t k)
variable {X : t.TypeOneModules k} {i : a.integrableModule ⟶ X} {p : X ⟶ a.integrableModule} {w : i ≫ p = 0}
  (h : (ShortComplex.mk i p w).ShortExact)
include h

theorem selfExtension_split : IsSplitEpi p := by
  let : Simple a.integrableModule.obj := inferInstanceAs (Simple a.alcoveModule)
  exact a.selfExtension_split_of_factorial a.coord_factorial_ne_zero (A := a.integrableModule)
    a.alcoveVector_highest h

end CatLib.WZW.Weight
