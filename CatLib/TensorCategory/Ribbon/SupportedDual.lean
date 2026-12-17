/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:35:42 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Supported
public import CatLib.FusionCategory.Grothendieck.FusionDuality

/-! # Dual closure of finite tensor support

In a braided semisimple tensor category, multiplication by a dual is
transpose to multiplication by the object. The squared multiplicities of
each product sum to the dimension of its endomorphism space, which is
unchanged when one factor is dualized. Comparing these sums over a finite
tensor-closed set shows that multiplying by duals cannot leave the set.
This argument allows an infinite ambient set of simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.simpleSupport
open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [LocallyFinite k C]

private theorem swap {Z : C} [Simple Z] {X : C} (ss : IsFiniteSemisimple X) :
    Module.finrank k (Z ⟶ X) = Module.finrank k (X ⟶ Z) := by
  obtain ⟨n, V, hV, ⟨e⟩⟩ := ss
  let (j : Fin n) : Simple (V j) := hV j
  refine (hom_finrank_map_of_decomposition k e (𝟭 C) Z).trans ?_
  rw [((Linear.homCongr k e (Iso.refl Z)).trans (homFromBiproductLinearEquiv k V Z)).finrank_eq,
    Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  change Module.finrank k (Z ⟶ V i) = _
  rw [finrank_hom_simple_simple, finrank_hom_simple_simple, Iso.nonempty_iso_symm]

private theorem mass {X : C} (ss : IsFiniteSemisimple X) (s : Finset (SimpleClass C)) :
    (∑ i ∈ s, Module.finrank k (i.rep ⟶ X) ^ 2) ≤ Module.finrank k (X ⟶ X) ∧
    (simpleSupport (↑s) X → (∑ i ∈ s, Module.finrank k (i.rep ⟶ X) ^ 2) =
      Module.finrank k (X ⟶ X)) := by
  obtain ⟨n,v,⟨e⟩⟩ := ss.exists_rep_decomposition
  let m (i : SimpleClass C) := Module.finrank k (i.rep ⟶ X)
  have count (i : SimpleClass C) : m i ^ 2 = ∑ j, if v j = i then m i else 0 := by
    have a : m i = Fintype.card {j // v j = i} := by
      unfold m
      rw [i.finrank_hom_of_decomposition k v e, finrank_hom_simple_simple,
        ite_eq_left (Iso.nonempty_iso_refl _), mul_one]
    rw [sq, a, ← Finset.sum_filter, Finset.sum_const, Fintype.card_subtype, smul_eq_mul]
  have d : Module.finrank k (X ⟶ X) = ∑ j, m (v j) :=
    ((Linear.homCongr k e (Iso.refl X)).trans
      (homFromBiproductLinearEquiv k _ X)).finrank_eq.trans (Module.finrank_pi_fintype k)
  have a : ∑ i ∈ s, m i ^ 2 = ∑ j, if v j ∈ s then m (v j) else 0 := by
    simp_rw [count]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp
  change (∑ i ∈ s, m i ^ 2) ≤ _ ∧ (_ → (∑ i ∈ s, m i ^ 2) = _)
  rw [a,d]
  refine ⟨Finset.sum_le_sum (fun j _ => by split <;> simp), fun hx => ?_⟩
  exact Finset.sum_congr rfl fun j _ => ite_eq_left (mem_of_decomposition _ hx v e j)

theorem of_mass_eq {X : C} (ss : IsFiniteSemisimple X) (s : Finset (SimpleClass C))
    (h : (∑ i ∈ s, Module.finrank k (i.rep ⟶ X) ^ 2) = Module.finrank k (X ⟶ X)) :
    simpleSupport (↑s) X := by
  intro i hi
  by_contra hn
  have e := (mass k ss (insert i s)).1
  rw [Finset.sum_insert hn, h] at e
  have p := pow_pos ((Module.finrank_pos_iff_exists_ne_zero (R := k)).mpr hi) 2
  omega

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C]

omit [IsAlgClosed k] [LocallyFinite k C] in
private theorem dual_end (X Y : C) :
    Module.finrank k ((Xᘁ : C) ⊗ Y ⟶ (Xᘁ : C) ⊗ Y) = Module.finrank k (X ⊗ Y ⟶ X ⊗ Y) := by
  let := BraidedCategory.exactPairing_swap X (Xᘁ : C)
  let e := (α_ X (Xᘁ) Y).symm ≪≫ ((β_ X (Xᘁ)) ⊗ᵢ Iso.refl Y) ≪≫ α_ (Xᘁ) X Y
  exact ((tensorLeftHomLinearEquiv k Y X (Xᘁ : C) ((Xᘁ : C) ⊗ Y)).trans
    ((Linear.homCongr k (Iso.refl Y) e).trans
      (tensorLeftHomLinearEquiv k Y (Xᘁ : C) X (X ⊗ Y)).symm)).finrank_eq

include k in
/-- A finite set preserved by multiplication by `X` is also preserved by
multiplication by the right dual of `X`. -/
theorem dual_tensor (ss : ∀ X : C, IsFiniteSemisimple X) (s : Finset (SimpleClass C)) (X : C)
    (mul : ∀ i ∈ s, simpleSupport (↑s) (X ⊗ i.rep)) :
    ∀ i ∈ s, simpleSupport (↑s) ((Xᘁ : C) ⊗ i.rep) := by
  let d (Y : C) (i j : SimpleClass C) := Module.finrank k (j.rep ⟶ Y ⊗ i.rep) ^ 2
  have t (i j : SimpleClass C) : d (Xᘁ) i j = d X j i := by
    unfold d
    rw [swap k (ss _), (tensorLeftHomLinearEquiv k i.rep X (Xᘁ : C) j.rep).finrank_eq]
  have eq : ∑ i ∈ s, ∑ j ∈ s, d (Xᘁ) i j =
      ∑ i ∈ s, Module.finrank k ((Xᘁ : C) ⊗ i.rep ⟶ (Xᘁ : C) ⊗ i.rep) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp_rw [t, dual_end]
    exact (mass k (ss _) s).2 (mul i hi)
  intro i hi
  exact of_mass_eq k (ss _) s ((Finset.sum_eq_sum_iff_of_le fun j _ =>
    (mass k (ss ((Xᘁ : C) ⊗ j.rep)) s).1).mp eq i hi)

include k in
/-- Test closure on a finite family of chosen representatives. No duality
or multiplication rules for the labels need to be supplied. -/
theorem Closed.ofTensorRange (ss : ∀ X : C, IsFiniteSemisimple X) {I : Type*} [Finite I]
    (f : I ↪ SimpleClass C) (V : I → C) (p : ∀ i, (f i).rep ≅ V i)
    (u : I) (unit : V u ≅ 𝟙_ C)
    (tensor : ∀ i j, simpleSupport (Set.range f) (V i ⊗ V j)) :
    Closed (Set.range f) := by
  let P := simpleSupport (Set.range f)
  have mul : ∀ i ∈ Set.range f, ∀ j ∈ Set.range f, P (i.rep ⊗ j.rep) := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact P.prop_of_mono ((p i) ⊗ᵢ (p j)).hom (tensor i j)
  refine ⟨P.prop_of_mono unit.inv (range_mem f V p u), ?_, mul⟩
  intro i hi
  let s := (Set.finite_range f).toFinset
  have hs : (↑s : Set (SimpleClass C)) = Set.range f := Set.Finite.coe_toFinset _
  have h : ∀ j ∈ s, simpleSupport (↑s) (i.rep ⊗ j.rep) := by
    rw [hs]
    exact fun j hj => mul i hi j (hs ▸ (show j ∈ (↑s : Set (SimpleClass C)) from hj))
  have d := dual_tensor k ss s i.rep h (f u) (by simp [s])
  rw [hs] at d
  let e := (Iso.refl (i.repᘁ : C) ⊗ᵢ (p u ≪≫ unit)) ≪≫ ρ_ (i.repᘁ)
  exact P.prop_of_mono e.inv d

end CatLib.simpleSupport
