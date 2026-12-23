/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 13:57:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.TraceForm.SimpleFactor
public import CatLib.FusionCategory.AlgebraModuleDual

/-! # Simple algebra factors of a separable algebra in a fusion category -/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits AlgebraQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
  (A : Mon C)

include k in
/-- Split the regular bimodule into simple summands. Each summand is a
unital quotient algebra, with the projection of the original unit. -/
theorem simple_factors (sep : IsSeparableAlgebraObject A.X) :
    ∃ (n : ℕ) (B : Fin n → Mon C) (e : ∀ i, AlgebraFactor A.X (B i).X),
      (∀ i, Simple ((toActionModules (B i) (B i)).obj (Bimod.regular (B i)))) ∧
      (∀ i j, i ≠ j → (e i).inc ≫ (e j).proj = 0) ∧
      (∑ i, (e i).proj ≫ (e i).inc) = 𝟙 A.X := by
  let := RightModules.finiteAbelian_of_separable k A.X sep
  let : PreservesFiniteColimits (actionLeft (RightModules A.X) A.X) := (actionLeft_exact A.X).2
  let R := (toActionModules A A).obj (Bimod.regular A)
  have ss := LeftActionModules.semisimple (RightModules A.X) A.X k sep
    (RightModules.semisimple_of_fusion k sep) R
  obtain ⟨n,V,s,⟨a⟩⟩ := ss
  let q (i : Fin n) := a.hom ≫ biproduct.π V i
  let j (i : Fin n) := biproduct.ι V i ≫ a.inv
  let Y (i : Fin n) := (fromActionModules A A).obj (V i)
  let p (i : Fin n) : Bimod.regular A ⟶ Y i := (fromActionModules A A).map (q i)
  let r (i : Fin n) : Y i ⟶ Bimod.regular A := (fromActionModules A A).map (j i)
  have spl (i) : (r i).hom ≫ (p i).hom = 𝟙 (Y i).X :=
    congrArg (carrier A).map (show j i ≫ q i = 𝟙 _ by simp [j,q]) |>.trans
      ((carrier A).map_id _)
  let (i : Fin n) : Epi (p i).hom := by
    let : IsSplitEpi (p i).hom := IsSplitEpi.mk' ⟨(r i).hom,spl i⟩
    infer_instance
  refine ⟨n,fun i => algebra (p i),fun i => factor (p i) (r i) (spl i),fun i => ?_,?_,?_⟩
  · let : Simple ((toActionModules A A).obj (Y i)) := s i
    exact AlgebraQuotient.simple (p i)
  · intro i l h
    have w := congrArg (carrier A).map (show j i ≫ q l = 0 by simp [j,q,h])
    rw [Functor.map_zero] at w
    exact w
  · have total : (∑ i, q i ≫ j i) = 𝟙 R := by
      simp only [j,q,Category.assoc,← Preadditive.comp_sum]
      simp_rw [← Category.assoc (biproduct.π V _)]
      rw [← Preadditive.sum_comp,biproduct.total]
      simp
    have w := congrArg (carrier A).map total
    rw [Functor.map_sum,(carrier A).map_id] at w
    exact w

end CatLib.Bimodule
