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

variable {t : DynkinType} {k : ℕ} (a : Weight t k)
local notation "F" => TypeOne.forget (t.quantumDatum k) ⋙ FiniteModuleRep.forget ℂ (t.restricted k)
local notation "v" => a.alcoveVector
variable {X : t.TypeOneModules k} {i : a.integrableModule ⟶ X} {p : X ⟶ a.integrableModule} {w : i ≫ p = 0}
  (h : (ShortComplex.mk i p w).ShortExact)
include h

private theorem lift_top :
    ∃ x : X.obj.obj.V, GradedHighest a.val X.obj x ∧ p.hom.val.hom.hom x = v := by
  have hs : Function.Surjective p.hom.val.hom.hom := (h.map_of_exact (F)).moduleCat_surjective_g
  obtain ⟨y,hy⟩ := hs v
  let x := X.obj.p.proj a.degree y
  have e : p.hom.val.hom.hom x = v := by
    rw [show x = X.obj.p.proj a.degree y by rfl, ← proj_map, hy]
    exact a.alcoveVector_highest.proj
  have hx : X.obj.p.proj a.degree x = x := by
    have g := X.obj.p.projectors.apply_of_mem (b := a.degree) (x := x) ⟨y,rfl⟩ a.degree
    rw [ite_eq_left rfl] at g
    exact g
  have hn : x ≠ 0 := fun hz => a.alcoveVector_highest.ne_zero (by rw [← e, hz, map_zero])
  refine ⟨x, highest_of_degree X a hx hn ?_, e⟩
  have hb (j : a.alcoveModule.Index) : t.height (a.alcoveModule.p.degree j) ≤ t.height a.degree := by
    by_contra! lt
    have hj : a.alcoveModule.p.proj (a.alcoveModule.p.degree j) (a.alcoveModule.p.basis j) =
        a.alcoveModule.p.basis j := by simp
    exact lt.ne (congrArg t.height (a.eq_of_height_ge a.alcoveVector_highest hj
      (a.alcoveModule.p.basis.ne_zero j) lt.le))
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
  obtain ⟨u,hu⟩ := a.alcoveRepresentation_cyclic y hn v
  have htop : i.hom.val.hom.hom v = X.obj.obj.ρ (u*r) x := by
    change a.integrableModule.obj.obj.ρ u y = v at hu
    rw [← hu, i.hom.val.comm, hy, map_mul, Module.End.mul_apply]
  obtain ⟨c,hc⟩ := a.exists_topCoefficient (u*r)
  have eq : i.hom.val.hom.hom v = c • x := by
    have e := hc X.obj x hx
    rw [← htop, proj_map, show a.integrableModule.obj.p.proj a.degree v = v from a.alcoveVector_highest.proj] at e
    exact e
  have hzero := (ex _).mpr ⟨v,eq⟩
  rw [map_smul, hp] at hzero
  have hz := (smul_eq_zero.mp hzero).resolve_right a.alcoveVector_highest.ne_zero
  rw [hz, zero_smul] at eq
  have hi : Function.Injective i.hom.val.hom.hom := he.moduleCat_injective_f
  exact (a.alcoveVector_highest.ne_zero (hi (eq.trans (map_zero _).symm))).elim

/-- Every self-extension of a finite alcove simple in the type-one category splits. -/
theorem selfExtension_split : IsSplitEpi p := by
  obtain ⟨x,hx,hp⟩ := a.lift_top h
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
    exact hr.symm.trans (a.disjoint_top h hx hp r hy)
  have hm : Mono ((F).map (j ≫ p)) := (ModuleCat.mono_iff_injective _).mpr inj
  let : (F).ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
  have := (F).mono_of_mono_map hm
  have ne : j ≫ p ≠ 0 := by
    let z : Y.obj.obj.V := (⟨x, 1, by simp⟩ : S.space)
    intro hz
    exact a.alcoveVector_highest.ne_zero (hp.symm.trans
      (congrArg (fun f : Y ⟶ a.integrableModule => f.hom.val.hom.hom z) hz))
  have := isIso_of_mono_of_nonzero ne
  exact ⟨⟨⟨inv (j ≫ p) ≫ j, by rw [Category.assoc, IsIso.inv_hom_id]⟩⟩⟩

end CatLib.WZW.Weight
