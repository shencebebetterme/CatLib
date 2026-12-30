/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:49:17 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveSemisimple
public import CatLib.Modular.WZW.AdditiveGenerators

/-! # Highest summands in direct sums of alcove lines

A nonzero highest vector has a nonzero projection onto at least one
simple summand. Its weight determines that summand. In a tensor product,
apply this to the pure tensor of the two highest vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.Weight
open CategoryTheory MonoidalCategory Limits QuantumGroup.Lusztig
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ}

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

theorem retract_of_highest {X : t.TypeOneModules k} {x : X.obj.obj.V} (a : Weight t k)
    (hx : GradedHighest a.val X.obj x)
    {n : ℕ} (v : Fin n → Weight t k) (e : X ≅ ⨁ fun j => (v j).integrableModule) :
    Nonempty (Retract a.integrableModule X) := by
  let V := fun j => (v j).integrableModule
  obtain ⟨j,hj⟩ := exists_projection_ne hx.ne_zero V e
  have hi : GradedHighest a.val (v j).alcoveModule
      ((e.hom ≫ biproduct.π V j).hom.val.hom.hom x) :=
    hx.map (e.hom ≫ biproduct.π V j).hom hj
  let d : a.integrableModule ≅ V j := (typeOne _).isoMk
    (a.simpleIso a.realizable (X := (v j).alcoveModule) hi)
  let r : Retract (V j) (⨁ V) := ⟨biproduct.ι V j, biproduct.π V j, biproduct.ι_π_self _ _⟩
  exact ⟨(Retract.ofIso d).trans (r.trans (Retract.ofIso e.symm))⟩

theorem retract_sum_of_decomposition (a b c : Weight t k) (eq : a.val + b.val = c.val)
    {n : ℕ} (v : Fin n → Weight t k)
    (e : a.integrableModule ⊗ b.integrableModule ≅ ⨁ fun j => (v j).integrableModule) :
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) := by
  refine retract_of_highest (x := a.alcoveVector ⊗ₜ[ℂ] b.alcoveVector) c ?_ v e
  rw [← eq]
  exact a.alcoveVector_highest.tensor b.alcoveVector_highest

/-- Whenever the sum of two highest weights is allowed, its simple module
is a summand of the product in the type-one category. -/
theorem retract_sum (a b c : Weight t k) (eq : a.val + b.val = c.val) :
    Nonempty (Retract c.integrableModule (a.integrableModule ⊗ b.integrableModule)) := by
  obtain ⟨_,v,⟨e⟩⟩ := a.tensor_decomposition b (by
    rw [← t.level_add, eq]
    exact c.property)
  exact a.retract_sum_of_decomposition b c eq v e

end CatLib.WZW.Weight
