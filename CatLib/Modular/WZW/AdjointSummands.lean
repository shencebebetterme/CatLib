/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:41:18 +08:00
-/
module

public import CatLib.Modular.WZW.ProductTop
public import CatLib.Modular.WZW.TypeE8Linkage
public import CatLib.CategoryTheory.Linear.SurvivingIndecomposables

/-! # The exceptional summand of a product with the adjoint

For an alcove weight of level exactly k the highest tensor line lives
in a unique indecomposable summand. The other summands are simple, with
labels at most on the first wall. The exceptional summand has precisely
one possible partner of its top label, namely the starting weight.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory Limits QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}
local notation "D" => t.quantumDatum k

namespace Weight

/-- At least one summand detects any nonzero vector. -/
theorem exists_projection_ne {X : t.TypeOneModules k} {x : X.obj.obj.V} (hx : x ≠ 0)
    {n : ℕ} (V : Fin n → t.TypeOneModules k) (e : X ≅ ⨁ V) :
    ∃ j, (e.hom ≫ biproduct.π V j).hom.val.hom.hom x ≠ 0 := by
  by_contra! h
  let F := TypeOne.forget (t.quantumDatum k) ⋙
    FiniteModuleRep.forget ℂ (Specialized (t.quantumDatum k))
  have eq : ∑ j, (e.hom ≫ biproduct.π V j) ≫ (biproduct.ι V j ≫ e.inv) = 𝟙 X := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
  have q := congrArg (fun f : X ⟶ X => (F.map f).hom x) eq
  rw [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, F.map_id] at q
  apply hx
  refine q.symm.trans (Finset.sum_eq_zero fun j _ => ?_)
  change (biproduct.ι V j ≫ e.inv).hom.val.hom.hom
    ((e.hom ≫ biproduct.π V j).hom.val.hom.hom x) = 0
  rw [h, map_zero]

theorem second_subquotient_of_highest (a : Weight t (k+2)) (hk : 1 ≤ k)
    (hd : 2 < t.dualCoxeter) {X : t.TypeOneModules k} {x : X.obj.obj.V}
    (hx : GradedHighest a.val X.obj x) : IsSubquotientOf (a.secondModule hk hd) X := by
  let S := X.obj.orbit hx.proj
  let z : S.toWeightModule.obj.V := (⟨x,1,by simp⟩ : S.space)
  have hz : GradedHighest a.val S.toWeightModule z :=
    GradedHighest.of_injective S.inclusion (fun _ _ e => Subtype.ext e) hx
  have cyc (v : S.toWeightModule.obj.V) : ∃ r, S.toWeightModule.obj.ρ r z = v := by
    obtain ⟨r,e⟩ := (show (v : S.space).val ∈ LinearMap.range (X.obj.obj.eval x) from
      (v : S.space).property)
    exact ⟨r,Subtype.ext e⟩
  obtain ⟨f,hf,_⟩ := a.existsUnique_topMap_of_factorial (a.second_factorial hd) hz
    (a.secondVector_highest hk hd) cyc
  let Y : t.TypeOneModules k :=
    ⟨S.toWeightModule,WeightModule.HasIntegralWeights.of_mono X.property S.inclusion⟩
  let i : Y ⟶ X := (typeOne (D)).homMk S.inclusion
  let p : Y ⟶ a.secondModule hk hd := (typeOne (D)).homMk f
  let : (typeOne (D)).ι.ReflectsMonomorphisms := Functor.reflectsMonomorphisms_of_faithful _
  refine ⟨Y,i,p,(typeOne (D)).ι.mono_of_mono_map (inferInstanceAs (Mono S.inclusion)),
    epi_of_nonzero_to_simple ?_⟩
  intro h
  have e : f = 0 := congrArg (fun q : Y ⟶ a.secondModule hk hd => q.hom) h
  rw [e] at hf
  exact (a.secondVector_highest hk hd).ne_zero hf.symm

variable (a b : Weight t k)

/-- Translate a label by the highest long root. -/
def adjointSum : Weight t (k+2) :=
  ⟨a.val + t.adjointLabel,by
    rw [t.level_add,t.level_adjointLabel]
    exact Nat.add_le_add_right a.property _⟩

theorem adjointSum_level (ha : t.level a.val = k) : t.level a.adjointSum.val = k+2 := by
  change t.level (a.val + t.adjointLabel) = _
  rw [t.level_add,t.level_adjointLabel,ha]

variable (hk : 1 ≤ k) (hd : 2 < t.dualCoxeter) (ht : ∀ i, t.adjointLabel i ≤ 1)
local notation "V" => a.integrableModule ⊗ b.integrableModule
local notation "z" => a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector

/-- The top indecomposable is either simple, or contains both members of
the label pair and no other simple constituents. -/
def AdjointBlock (U : t.TypeOneModules k) : Prop :=
  Nonempty (U ≅ a.adjointSum.secondModule hk hd) ∨
    (IsSubquotientOf a.integrableModule U ∧
      IsSubquotientOf (a.adjointSum.secondModule hk hd) U ∧
      ∀ S [Simple S], IsSubquotientOf S U →
        Nonempty (S ≅ a.integrableModule) ∨ Nonempty (S ≅ a.adjointSum.secondModule hk hd))

include ht in
theorem adjointBlock_of_highest (ha : t.level a.val = k) {U : t.TypeOneModules k}
    (h : BoundedAbove U (k+2)) (d : Indecomposable U)
    {u : U.obj.obj.V} (hu : GradedHighest a.adjointSum.val U.obj u) :
    a.AdjointBlock hk hd U := by
  rcases h.indecomposable_second hk hd ht d with ⟨c,⟨e⟩⟩|⟨c,x,hc,hx,i,j,fac⟩
  · have : Simple U := Simple.of_iso e
    exact Or.inl (a.adjointSum.iso_second_of_highest hk hd hu)
  have hi := a.adjointSum.second_subquotient_of_highest hk hd hu
  have eq : a.adjointSum = x := by
    have h₁ := a.adjointSum_level ha
    have h₂ : t.level x.val = k+2 := by rw [hx,t.level_add,hc,t.level_adjointLabel]
    rcases secondLinked_of_indecomposable hk hd ht d _ _ hi j with e|⟨l,_⟩|⟨l,_⟩
    · exact e
    · omega
    · omega
  subst x
  have e : a = c := Subtype.ext (add_right_cancel hx)
  subst c
  exact Or.inr ⟨i,j,fac⟩

include ht in
theorem adjoint_summands (ha : t.level a.val = k) (hb : b.val = t.adjointLabel)
    {n : ℕ} (W : Fin n → t.TypeOneModules k) (d : ∀ j, Indecomposable (W j))
    (e : (V) ≅ ⨁ W) :
    ∃ i, a.AdjointBlock hk hd (W i) ∧
      ∀ j, j ≠ i → ∃ c : Weight t (k+1), Nonempty (W j ≅ c.closedModule hk) := by
  have top : GradedHighest a.adjointSum.val (V).obj (z) := by
    change GradedHighest (a.val + t.adjointLabel) _ _
    rw [← hb]
    exact a.alcoveVector_highest.tensor b.alcoveVector_highest
  obtain ⟨i,hi⟩ := exists_projection_ne top.ne_zero W e
  refine ⟨i,a.adjointBlock_of_highest hk hd ht ha
    ((a.adjoint_tensor_bound b hb).of_mono (biproduct.ι W i ≫ e.inv)) (d i)
    (top.map (e.hom ≫ biproduct.π W i).hom hi),?_⟩
  intro j hj
  have h : BoundedAbove (W j) (k+1) := by
    by_contra h
    obtain ⟨u,hu⟩ := a.adjoint_outer_mono b hb (biproduct.ι W j ≫ e.inv) h
    apply hi
    rw [← hu]
    have eq : (biproduct.ι W j ≫ e.inv) ≫ (e.hom ≫ biproduct.π W i) = 0 := by
      simp [biproduct.ι_π_ne W hj]
    exact congrArg (fun f : W j ⟶ W i => f.hom.val.hom.hom u) eq
  have : FiniteDimensional ℂ (End (W j)) := End.linearEquiv.symm.finiteDimensional
  have : Simple (W j) :=
    (image_simple_or_zero ℂ (𝟭 _) (d j) (h.semisimple_closed hk)).resolve_right (d j).1
  exact h.simple_closed hk

end Weight

namespace TypeE8

theorem adjoint_summands (hk : 2 ≤ k) (a : Weight E₈ k) (ha : E₈.level a.val = k) :
    ∃ n : ℕ, ∃ W : Fin n → E₈.TypeOneModules k,
      Nonempty (a.integrableModule ⊗ (adjoint hk).integrableModule ≅ ⨁ W) ∧
      ∃ i, Indecomposable (W i) ∧ a.AdjointBlock (le_trans (by decide) hk) dualCoxeter_gt_two (W i) ∧
        ∀ j, j ≠ i → ∃ c : Weight E₈ (k+1), Nonempty (W j ≅ c.closedModule (le_trans (by decide) hk)) := by
  obtain ⟨n,W,d,⟨e⟩⟩ := (LocallyFinite.finite_length ℂ
    (a.integrableModule ⊗ (adjoint hk).integrableModule)).exists_indecomposable_decomposition
  obtain ⟨i,hi,hj⟩ := a.adjoint_summands (adjoint hk) (le_trans (by decide) hk)
    dualCoxeter_gt_two adjoint_small ha rfl W d e
  exact ⟨n,W,⟨e⟩,i,d i,hi,hj⟩

end TypeE8
end CatLib.WZW
