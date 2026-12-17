/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:27:40 +08:00
-/
module

public import CatLib.FusionCategory.Equivariant.WeightedSum

/-! # Recovering a fusion subcategory from restricted intertwiners -/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {G C : Type*} [Group G] [Category* C] [CategoricalGroupAction G C]
local notation "D" => EquivariantObject G C
local notation "cc" => conjugateCarrier
variable (k : Type*) [Field k] [FusionCategory k C] [TensorGroupAction k G C]
local notation "I" => 𝟙_ (EquivariantObject G C)
variable {P : ObjectProperty (EquivariantObject G C)}
variable [Fintype G] [CharZero k]
include k

/-- If a simple has a nonzero arrow into an object of P which intertwines
the action of the carrier kernel, then the simple belongs to P. -/
theorem simple_mem_of_fixed (hp : IsTensorSubcategory P) {X Y : D} [Simple X] (y : P Y)
    {f : X.obj ⟶ Y.obj} (nf : f ≠ 0) (hf : ∀ g ∈ carrierKernel P, cc g X Y f = f) : P X := by
  by_contra hn
  have vanish : VanishesOn k P X (fun _ => 1) := by
    intro Z z a
    have eq : carrierSum X Z a = 0 := by
      by_contra nz
      let := mono_of_nonzero_from_simple nz
      exact hn (hp.subquotient ⟨X,carrierSum X Z a,𝟙 X,inferInstance,inferInstance⟩ z)
    simpa only [one_smul] using (show (∑ t : G, cc t X Z a) = 0 from congrArg Hom.hom eq)
  let S := Finset.univ.filter (fun g => g ∈ carrierKernel P)
  have pos : 0 < S.card := Finset.card_pos.mpr
    ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(carrierKernel P).one_mem⟩⟩
  have eq := vanish.kernel hp Y y f
  have e : (S.card : k) • f = 0 := by
    rw [Nat.cast_smul_eq_nsmul,← Finset.sum_const]
    refine Eq.trans ?_ eq
    unfold S
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t ∈ carrierKernel P
    · simp [ht,hf t ht]
    · simp [ht]
  exact (smul_ne_zero (Nat.cast_ne_zero.mpr pos.ne' : (S.card : k) ≠ 0) nf) e

/-- A restricted equivariant embedding suffices for membership. The group
is recovered solely from carrier maps between objects of the subcategory. -/
theorem mem_iff_fixed_embedding (hp : IsTensorSubcategory P) (X : D) :
    P X ↔ ∃ (Y : D) (_ : P Y) (f : X.obj ⟶ Y.obj), Mono f ∧
      ∀ g ∈ carrierKernel P, cc g X Y f = f := by
  refine ⟨fun x => ⟨X,x,𝟙 _,inferInstance,fun g _ => conjugateCarrier_fixed g (𝟙 X)⟩,?_⟩
  rintro ⟨Y,y,f,m,hf⟩
  apply (hp.iff_support k X).mpr
  rintro i ⟨a,na⟩
  apply simple_mem_of_fixed k hp y (f := a.hom ≫ f)
  · intro eq
    exact na (Hom.ext (by rw [zero_hom]; exact (cancel_mono f).mp (eq.trans zero_comp.symm)))
  · intro g hg
    rw [conjugateCarrier_comp g i.rep X Y,conjugateCarrier_fixed g a,hf g hg]

end CatLib.EquivariantObject
