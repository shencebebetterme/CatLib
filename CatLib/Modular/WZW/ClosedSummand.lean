/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:18:02 +08:00
-/
module

public import CatLib.Modular.WZW.ClosedModule

/-! # Detecting summands by highest vectors on the closed alcove

The integral toral action supplies the lowering relations automatically.
A homogeneous vector killed by the positive divided powers therefore
detects a summand in any decomposition into closed-alcove simples.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory Limits QuantumGroup QuantumGroup.Lusztig DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k ℓ : ℕ} {X : t.TypeOneModules k} {v : X.obj.obj.V}
local notation "D" => t.quantumDatum k

theorem gradedHighest_of_killed (x : Weight t ℓ) (he : X.obj.p.proj x.degree v = v)
    (hn : v ≠ 0) (hp : ∀ i n, 0 < n → X.obj.obj.ρ (dp (D) .pos i n) v = 0) :
    GradedHighest x.val X.obj v := by
  have hi (i) : X.obj.HighestAt i x.degree v := ⟨X.property _ _ he, hp i⟩
  exact ⟨⟨⟨X.obj.hasWeight_of_proj he, hp⟩,
    fun i => (hi i).lower_zero (m := x.val i) rfl⟩,hn,he⟩

theorem occurs_of_highest (hk : 1 ≤ k) (x : Weight t (k+1))
    (hv : GradedHighest x.val X.obj v) {m : ℕ} (f : Fin m → Weight t (k+1))
    (e : X ≅ ⨁ fun j => (f j).closedModule hk) : ∃ i, f i = x := by
  let V := fun j => (f j).closedModule hk
  have occurs (j) (hn : (e.hom ≫ biproduct.π V j).hom.val.hom.hom v ≠ 0) :
      f j = x := by
    have h := hv.map (e.hom ≫ biproduct.π V j).hom hn
    have u := (f j).closedVector_highest hk
    have : Simple (V j).obj := (f j).simple_closed_underlying hk
    apply degree_injective
    rcases le_total (t.height (f j).degree) (t.height x.degree) with l|l
    · exact (f j).eq_of_height_ge_of_factorial (f j).closed_factorial u h.proj h.ne_zero l
    · exact (x.eq_of_height_ge_of_factorial x.closed_factorial h u.proj u.ne_zero l).symm
  by_contra! h
  let F := TypeOne.forget (D) ⋙ FiniteModuleRep.forget ℂ (Specialized (D))
  have eq : ∑ j, (e.hom ≫ biproduct.π V j) ≫ (biproduct.ι V j ≫ e.inv) = 𝟙 X := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _) (biproduct.ι V _) e.inv]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id]
  have q := congrArg (fun g : X ⟶ X => (F.map g).hom v) eq
  rw [F.map_sum, ModuleCat.hom_sum, LinearMap.sum_apply, F.map_id] at q
  apply hv.ne_zero
  refine q.symm.trans (Finset.sum_eq_zero fun j _ => ?_)
  have z : (e.hom ≫ biproduct.π V j).hom.val.hom.hom v = 0 :=
    Classical.byContradiction fun hn => h j (occurs j hn)
  change (biproduct.ι V j ≫ e.inv).hom.val.hom.hom
    ((e.hom ≫ biproduct.π V j).hom.val.hom.hom v) = 0
  rw [z, map_zero]

end CatLib.WZW.Weight
